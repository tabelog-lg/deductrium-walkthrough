/* ==========================================================================
   viewer.js · 攻略存档「按需查看」
   --------------------------------------------------------------------------
   不预生成任何 .md 对应的 HTML：浏览器打开 view.html?f=archives/xxx.md 时，
   才 fetch 那一份 Markdown，用 markdown-it 在客户端渲染；数学公式交给 KaTeX。

   渲染分成两层：
   1) 纯字符串管线（assets/viewer-render.js）：代码块 / 公式占位、`\newcommand`
      收集成 KaTeX macros、以及「白名单 HTML」（<details><summary><a><b><br>
      <span style> 等）的掩码与回填。只产出 HTML 字符串，不碰 DOM。
   2) 本文件负责 DOM 侧：注入 HTML、把数学占位符换成 KaTeX 容器、按需渲染公式、
      生成侧边目录、给代码块加一键复制。

   两个针对 Deductrium 存档的特殊处理（细节见 viewer-render.js 顶部注释）：
   1) 游戏里 $0 / $1 / $0→$1 是「替换变量」，不是行内公式。若照搬 KaTeX 默认
      $...$ 规则，整篇攻略会被撕碎；因此行内公式走启发式白名单，块级 $$...$$ 与
      \[...\] 才无条件渲染，并提供 ?nomath=1 关公式开关。
   2) 存档里的 <Esc> <a1> 等是游戏记号，而 <details><summary>、<a id>、<b> 又是
      真的 HTML。markdown-it 保持 html:false，白名单内的真实 HTML 由管线先掩码成
      占位符、渲染后原样回填；白名单外的尖括号一律按纯文本转义。
   ========================================================================== */
(function () {
    'use strict';

    var Render = window.DeductriumRender;
    var $ = function (s) { return document.querySelector(s); };
    var params = new URLSearchParams(location.search);
    var rawFile = params.get('f') ||
        (location.hash ? decodeURIComponent(location.hash.slice(1)) : '');
    var noMath = params.get('nomath') === '1';

    function esc(s) {
        return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
            return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
        });
    }

    /* 只允许 archives/ 与 static/ 下的规范 ASCII 文件名，杜绝任意路径读取 */
    var FILE_RE = /^(archives|static)\/[A-Za-z0-9_-]+\.md$/;

    var elBody = $('#md-body');
    var elStatus = $('#md-status');
    var elMeta = $('#md-meta');
    var elTitle = $('#md-title');
    var elToc = $('#md-toc');
    var elDl = $('#md-download');
    var elRaw = $('#md-raw');
    var elMathToggle = $('#md-math-toggle');

    function fail(msg, detail) {
        elStatus.className = 'md-status is-error';
        elStatus.innerHTML = '<strong>' + esc(msg) + '</strong>' +
            (detail ? '<p>' + esc(detail) + '</p>' : '') +
            '<p><a href="index.html">← 返回攻略存档</a></p>';
        elStatus.hidden = false;
        elBody.hidden = true;
    }

    /* 文件名里的 13 位毫秒时间戳 → UTC+8 显示（与 gen_walkthrough.py 口径一致） */
    function fmtTime(name) {
        var m = name.match(/_(\d{13})\.md$/);
        if (!m) return '';
        var ms = Number(m[1]);
        if (!isFinite(ms)) return '';
        var d = new Date(ms + 8 * 3600 * 1000); // 借 UTC getter 读 UTC+8 墙上时间
        return d.getUTCFullYear() + '年' + (d.getUTCMonth() + 1) + '月' + d.getUTCDate() + '日 ' +
            d.getUTCHours() + ':' + String(d.getUTCMinutes()).padStart(2, '0');
    }

    /* 用 DOM 回填数学占位符（textContent 赋值，天然防注入）；KaTeX 在后面统一渲染 */
    function restoreMath(root, segs) {
        var walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT, null, false);
        var nodes = [], n;
        while ((n = walker.nextNode())) nodes.push(n);
        var re = /ZZMATHSEG(\d+)ZZ/g;
        nodes.forEach(function (node) {
            var txt = node.nodeValue;
            if (txt.indexOf('ZZMATHSEG') === -1) return;
            var frag = document.createDocumentFragment(), last = 0, m;
            re.lastIndex = 0;
            while ((m = re.exec(txt)) !== null) {
                if (m.index > last) frag.appendChild(document.createTextNode(txt.slice(last, m.index)));
                var seg = segs[+m[1]];
                if (seg && seg.tex) {
                    var sp = document.createElement('span');
                    sp.className = seg.kind === 'block' ? 'md-math-block' : 'md-math-inline';
                    sp.textContent = seg.kind === 'block'
                        ? '$$' + seg.tex + '$$'
                        : '\\(' + seg.tex + '\\)';
                    frag.appendChild(sp);
                }
                last = re.lastIndex;
            }
            if (last < txt.length) frag.appendChild(document.createTextNode(txt.slice(last)));
            node.parentNode.replaceChild(frag, node);
        });
    }

    /* 白名单 HTML 回填后浏览器会按自身规则修正嵌套（<details> 从 <p> 里被提升出来），
       排完这轮嵌套后，把「只有空白、没有子节点」的空段落清掉，避免多出空行间距 */
    function cleanEmptyParas(root) {
        Array.prototype.slice.call(root.querySelectorAll('p')).forEach(function (p) {
            if (p.children.length === 0 && !/\S/.test(p.textContent)) {
                p.parentNode.removeChild(p);
            }
        });
    }

    function buildToc(root) {
        var hs = root.querySelectorAll('h2, h3');
        if (!hs.length) { elToc.hidden = true; return; }
        var html = '<div class="md-toc__title">本页目录</div><ul>';
        Array.prototype.forEach.call(hs, function (h, i) {
            if (!h.id) h.id = 'sec-' + i;
            html += '<li class="md-toc__' + h.tagName.toLowerCase() + '">' +
                '<a href="#' + h.id + '">' + esc(h.textContent) + '</a></li>';
        });
        elToc.innerHTML = html + '</ul>';
        elToc.hidden = false;
    }

    /* ---------- 主流程 ---------- */
    if (!rawFile || !FILE_RE.test(rawFile) || rawFile.indexOf('..') !== -1) {
        fail('没有指定有效的存档文件',
             '正确的地址形如 view.html?f=archives/ch1_1793907529136.md；仅接受 archives/ 与 static/ 下的文件。');
        return;
    }

    var shortName = rawFile.split('/').pop();
    document.title = shortName + ' · 攻略存档';
    elTitle.textContent = shortName;
    elDl.href = rawFile;
    elDl.setAttribute('download', shortName);
    elRaw.href = rawFile;

    var metaBits = [];
    var t = fmtTime(shortName);
    if (t) metaBits.push(t);
    elMeta.textContent = metaBits.join(' · ');

    elMathToggle.textContent = noMath ? '公式：关（点击开启）' : '公式：开（点击关闭）';
    elMathToggle.addEventListener('click', function () {
        var u = new URL(location.href);
        if (noMath) u.searchParams.delete('nomath'); else u.searchParams.set('nomath', '1');
        location.href = u.toString();
    });

    /* ★ 每次都回源取当前部署的那一份 .md。
       早期版本用 `cache: 'force-cache'`，浏览器会一直复用第一次看到的旧文件：
       仓库里的存档被替换/覆盖、Pages 也重新部署了，页面却仍显示旧内容（例如示例文档），
       而且连一个网络请求都不发，极难察觉。
       时间戳让 URL 每次不同（破浏览器 / CDN 的 URL 级缓存），no-store 禁止条件请求。
       代价是每次查看多一次全量下载（中位 15 KB、最大 130 KB），存档站完全可接受。
       下载 / 原文按钮仍是直链，不受影响。 */
    var mdUrl = encodeURI(rawFile) + '?v=' + Date.now();
    fetch(mdUrl, { cache: 'no-store' })
        .then(function (r) {
            if (!r.ok) throw new Error('HTTP ' + r.status);
            return r.text();
        })
        .then(function (text) {
            if (text.charCodeAt(0) === 0xFEFF) text = text.slice(1); // 去 BOM
            elMeta.textContent = (t ? t + ' · ' : '') +
                text.length.toLocaleString('zh-CN') + ' 字符 · 按需渲染（未预生成 HTML）';

            /* markdown-it：html:false 是关键 —— 存档里的 <Esc> <a1> <s> 等
               多为游戏记号而非 HTML，转义显示才不丢内容，同时杜绝 XSS。
               真正的 HTML（details/summary/a/b/br/span…）由白名单管线单独处理，
               见 viewer-render.js 顶部注释。 */
            var md = window.markdownit({
                html: false, linkify: true, breaks: false, typographer: false
            });
            var defaultLink = md.renderer.rules.link_open || function (tokens, idx, opts, env, self) {
                return self.renderToken(tokens, idx, opts);
            };
            md.renderer.rules.link_open = function (tokens, idx, opts, env, self) {
                var tok = tokens[idx], href = tok.attrGet('href') || '';
                if (/^https?:\/\//i.test(href)) {
                    tok.attrSet('target', '_blank');
                    tok.attrSet('rel', 'noopener noreferrer');
                } else if (/\.md($|[#?])/i.test(href)) {
                    var m = href.match(/(?:^|\/)((?:archives|static)\/[A-Za-z0-9_-]+\.md)(?:[#?]|$)/);
                    if (m) tok.attrSet('href', 'view.html?f=' + encodeURIComponent(m[1]));
                }
                return defaultLink(tokens, idx, opts, env, self);
            };

            if (!Render) throw new Error('渲染管线 viewer-render.js 未加载');
            var out = Render.assemble(text, md, { noMath: noMath });
            elBody.innerHTML = out.html;
            cleanEmptyParas(elBody);
            restoreMath(elBody, out.segs);

            if (!noMath && window.renderMathInElement && window.katex) {
                try {
                    window.renderMathInElement(elBody, {
                        delimiters: [
                            { left: '$$', right: '$$', display: true },
                            { left: '\\(', right: '\\)', display: false }
                        ],
                        ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code', 'option'],
                        macros: out.macros,
                        throwOnError: false,
                        strict: false,
                        trust: true,
                        errorColor: '#c0392b'
                    });
                } catch (e) {
                    console.warn('[viewer] KaTeX 渲染跳过：', e);
                }
            }

            buildToc(elBody);
            elStatus.hidden = true;
            elBody.hidden = false;

            /* 代码块一键复制。
               注意：按钮本身是 <pre> 的子元素（CSS 里 .md-copy 靠 position:absolute 定位），
               所以整块取 pre.innerText 会把按钮上的「复制」「已复制」也写进剪贴板；
               这里只取 <code> 节点的 textContent。 */
            Array.prototype.forEach.call(elBody.querySelectorAll('pre'), function (pre) {
                var btn = document.createElement('button');
                btn.className = 'md-copy';
                btn.type = 'button';
                btn.textContent = '复制';
                btn.addEventListener('click', function () {
                    var codeEl = pre.querySelector('code');
                    var text = codeEl ? codeEl.textContent
                                      : Array.prototype.filter.call(
                                            pre.childNodes,
                                            function (n) { return n !== btn; }
                                        ).map(function (n) { return n.textContent || ''; }).join('');
                    navigator.clipboard.writeText(text).then(function () {
                        btn.textContent = '已复制';
                        setTimeout(function () { btn.textContent = '复制'; }, 1500);
                    }, function (e) {
                        /* 非安全上下文 / 权限被拒时 writeText 会 reject，别让它静默失败 */
                        btn.textContent = '复制失败';
                        setTimeout(function () { btn.textContent = '复制'; }, 1500);
                        console.warn('[viewer] 复制到剪贴板失败：', e);
                    });
                });
                pre.appendChild(btn);
            });
        })
        .catch(function (e) {
            /* 双击本地 .html 打开时走 file:// 协议，浏览器禁止页面 fetch 本地文件，
               这里给出可执行的本地服务提示，而不是让人以为缺文件/缺依赖。 */
            var isFile = location.protocol === 'file:';
            fail(isFile ? '浏览器不允许 file:// 页面读取本地 .md 文件' : '无法读取该存档',
                 isFile
                     ? '请在仓库根目录运行本地静态服务（如 python -m http.server 8000），' +
                       '再打开 http://localhost:8000/view.html?f=' + rawFile +
                       ' 。依赖都已在 assets/vendor 里，无需额外下载。'
                     : e.message + ' —— 文件可能已被移动或删除。');
        });
})();
