/* ==========================================================================
   viewer-render.js · Markdown → HTML 的纯字符串预处理管线
   --------------------------------------------------------------------------
   只做字符串变换、不碰 DOM，因此浏览器里由 viewer.js 调用，
   node 里也能直接 require 做冒烟测试。

   管线（顺序固定）：
     1. maskCode          代码块 / 行内代码 → ZZCODESEG 占位，避免里面的 $ 被当公式
     2. extractMath       $$…$$ / \[…\] / 启发式行内 $…$ → ZZMATHSEG 占位
     3. maskDetails       <details>…</details> 整块 → 占位符，正文单独用 markdown 渲染
     4. maskInlineHtml    白名单内的行内标签（<a> <b> <br> <span> …）→ 占位符
     5. unmaskCode        还原代码占位符
     6. md.render         交给 markdown-it（html:false，其余尖括号一律转义）
     7. substituteTokens  把 HTML 占位符换回就地构造的标签

   为什么需要「白名单 HTML」：
   * 存档里的 <Esc>、<a1>、<s> 是按键和游戏记号，markdown-it 开 html:true 会
     把它们当标签吞掉，还会引入 XSS；所以 html:false 必须保持关闭。
   * 但存档 / 静态文档里确实有很多真实 HTML：<details><summary><b> 折叠块
     （历史存档里 4000+ 个）、<a id="…"></a> 锚点、<br>、<big>、<span style> …
   * 折中方案：在字符串阶段就把这些「已知安全」的标签逐个掩码成占位符，渲染完
     再原样回填；未列入白名单的尖括号（游戏记号、数学符号）仍按纯文本转义。
   * attribute 只保留白名单（id/href/title/class/style…），href/src 剥掉
     javascript:/vbscript:/data: 等危险协议，事件属性一概不认。
   * <details> 块的正文包含代码块、公式、列表，必须单独交给 markdown-it 渲染一次，
     因此整块替换为占位符（内部保持原有 markdown 结构），而不是逐个标签替换。

   导出的唯一入口：
     DeductriumRender.assemble(text, md, { noMath: Boolean }) → { html, segs, macros }
   ========================================================================== */
(function (factory) {
    'use strict';
    var api = factory();
    if (typeof module === 'object' && module && module.exports) module.exports = api;
    if (typeof window !== 'undefined') window.DeductriumRender = api;
})(function () {
    'use strict';

    /* ======================================================================
       通用工具
       ====================================================================== */
    function esc(s) {
        return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
            return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
        });
    }

    function decodeEntities(s) {
        return String(s).replace(/&(#x?[0-9A-Fa-f]+|[A-Za-z]+);/g, function (m, body) {
            if (body.charAt(0) === '#') {
                var code = /^#x/i.test(body)
                    ? parseInt(body.slice(2), 16)
                    : parseInt(body.slice(1), 10);
                if (!isFinite(code)) return m;
                try {
                    return String.fromCodePoint(code);
                } catch (e) {
                    return m;
                }
            }
            switch (body.toLowerCase()) {
                case 'lt': return '<';
                case 'gt': return '>';
                case 'amp': return '&';
                case 'quot': return '"';
                case 'apos': return "'";
            }
            return m;
        });
    }

    /* ======================================================================
       1. 保护代码块 / 行内代码，避免里面的 $ 被当成公式
       ====================================================================== */
    function maskCode(src, bag) {
        // fenced：``` 或 ~~~，允许带语言名；多行
        src = src.replace(/^(```|~~~)[^\n]*\n[\s\S]*?^\1[ \t]*$/gm, function (m) {
            var i = bag.push(m) - 1;
            return '\n\nZZCODESEG' + i + 'ZZ\n\n';
        });
        // inline：`...`
        src = src.replace(/`[^`\n]+`/g, function (m) {
            var i = bag.push(m) - 1;
            return 'ZZCODESEG' + i + 'ZZ';
        });
        return src;
    }

    function unmaskCode(src, bag) {
        return src.replace(/ZZCODESEG(\d+)ZZ/g, function (_, i) {
            return bag[+i] || '';
        });
    }

    /* ======================================================================
       2. 抽出数学片段，用占位符顶替
       ====================================================================== */
    function extractMath(src, segs, noMath) {
        function push(kind, tex) {
            var i = segs.push({ kind: kind, tex: tex }) - 1;
            return 'ZZMATHSEG' + i + 'ZZ';
        }
        // 块级 $$...$$（含 \newcommand 定义块）
        src = src.replace(/\$\$([\s\S]*?)\$\$/g, function (_, tex) {
            return '\n\n' + push('block', tex.trim()) + '\n\n';
        });
        // 块级 \[...\]
        src = src.replace(/\\\[([\s\S]*?)\\\]/g, function (_, tex) {
            return '\n\n' + push('block', tex.trim()) + '\n\n';
        });
        // 行内 $...$：启发式，只对「看起来真像 LaTeX」的片段生效
        src = src.replace(/(?<!\$)\$([^$\n]+)\$(?!\$)/g, function (m, inner) {
            if (noMath || !isInlineMath(inner)) return m;
            return push('inline', inner.trim());
        });
        return src;
    }

    /* 行内 $...$ 是否真公式（启发式白名单）：
       - 含中文一律不是公式（存档里「$0全部替换为$1」这类叙述很容易被 $ 配对切进来）；
       - 数字开头（$0 $1）、含游戏逻辑符号（→><|~&∧∨¬⊢…）的是替换变量/游戏记号——
         但先看反斜杠命令：\ra \eqs \lambda \L… 开头/出现的几乎都是 LaTeX，直接渲染
         （这类公式里常混有原始 → / ≃ 等符号，不能再按游戏符号排除）；
       - 反斜杠控制符（\: \, \; \! '\ '）同理；
       - 其余只认「标识符/类型标注」形如 a、a:A、x,y:A、p:x=y（长度受限）。 */
    function isInlineMath(s) {
        if (/[\u3000-\u9fff\uff00-\uffef]/.test(s)) return false; // 中文 / 全角叙述
        if (/\\[A-Za-z]/.test(s)) return true;                   // \ra \eqs \L \lambda ...
        if (/\\[,;:! ]/.test(s)) return true;                    // \: \, \; \! '\ ' 控制符
        if (/^\d/.test(s)) return false;                         // $0 $1 等替换变量
        if (/[→><|~&∧∨¬⊢￫≃≔]/.test(s)) return false;            // 游戏逻辑符号
        if (s.length > 40) return false;
        return /^[A-Za-z][A-Za-z0-9]*(?:[,:=][A-Za-z][A-Za-z0-9]*)*$/.test(s); // a / a:A / x,y:A / p:x=y
    }

    /* ======================================================================
       3. 白名单 HTML：标签表 & 属性清洗
       ====================================================================== */
    // attrs：该标签允许保留的属性（其余一律丢弃）；href/src/style 会再做协议检查
    var TAG_WHITELIST = {
        a:       { attrs: ['id', 'href', 'title', 'class', 'name'] },
        details: { attrs: ['open', 'class'] },
        summary: { attrs: ['class'] },
        p:       { attrs: ['class'] },
        b:       { attrs: ['class', 'id', 'title'] },
        strong:  { attrs: ['class', 'id', 'title'] },
        i:       { attrs: ['class', 'id', 'title'] },
        em:      { attrs: ['class', 'id', 'title'] },
        u:       { attrs: ['class', 'id', 'title'] },
        s:       { attrs: ['class', 'id', 'title'] },
        del:     { attrs: ['class', 'id', 'title'] },
        ins:     { attrs: ['class', 'id', 'title'] },
        mark:    { attrs: ['class', 'id', 'title'] },
        small:   { attrs: ['class', 'id', 'title'] },
        big:     { attrs: ['class', 'id', 'title'] },
        sup:     { attrs: ['class', 'id', 'title'] },
        sub:     { attrs: ['class', 'id', 'title'] },
        kbd:     { attrs: ['class', 'id', 'title'] },
        code:    { attrs: ['class', 'id', 'title'] },
        var:     { attrs: ['class', 'id', 'title'] },
        cite:    { attrs: ['class', 'id', 'title'] },
        q:       { attrs: ['class', 'id', 'title'] },
        abbr:    { attrs: ['class', 'id', 'title'] },
        span:    { attrs: ['class', 'id', 'title', 'style'] },
        br:      { attrs: ['class'] },
        wbr:     { attrs: [] },
        hr:      { attrs: ['class'] },
        img:     { attrs: ['src', 'alt', 'width', 'height', 'title', 'class'] },
        iframe:  { attrs: ['src', 'width', 'height', 'frameborder', 'allow', 'allowfullscreen', 'title', 'class'] }
    };
    var BOOLEAN_ATTRS = { open: 1, allowfullscreen: 1 };
    var VOID_TAGS = { br: 1, wbr: 1, hr: 1, img: 1 };

    // 标签名 + 属性（属性串容忍引号里的 < > / " '）；属性值引号内外的 < > 都被保护
    var TAG_RE = /<(\/?)([A-Za-z][A-Za-z0-9-]*)((?:[^<>"']|"[^"]*"|'[^']*')*?)(\/?)>/g;
    var ATTR_RE = /([A-Za-z_:][-A-Za-z0-9_:.]*)(?:\s*=\s*("[^"]*"|'[^']*'|[^\s"'=<>`]+))?/g;

    function parseAttrs(raw) {
        var out = {};
        if (!raw) return out;
        var m;
        ATTR_RE.lastIndex = 0;
        while ((m = ATTR_RE.exec(raw)) !== null) {
            var name = m[1].toLowerCase();
            if (Object.prototype.hasOwnProperty.call(out, name)) continue;
            out[name] = m[2] === undefined ? '' : m[2].replace(/^["']|["']$/g, '');
        }
        return out;
    }

    /* URL 安全检查：浏览器解析 URL 前会剥掉制表符/换行等控制字符，
       所以探测协议名要先去掉控制字符；属性里的 HTML 实体也要先解码，
       否则 java&#x0A;script: 这类写法可以绕过检查。 */
    function probeScheme(s) {
        return String(s).replace(/[\u0000-\u0020\u007f-\u009f]/g, '');
    }

    function safeHref(v) {
        var s = String(v).trim();
        var m = /^([A-Za-z][A-Za-z0-9+.-]*):/.exec(probeScheme(s));
        if (m) return /^(https?|mailto)$/i.test(m[1]) ? s : null;
        return s; // 相对路径 / #fragment
    }

    function safeSrc(v) {
        var s = String(v).trim();
        var m = /^([A-Za-z][A-Za-z0-9+.-]*):/.exec(probeScheme(s));
        if (m) return /^https?$/i.test(m[1]) ? s : null;
        return s;
    }

    function safeStyle(v) {
        var s = String(v).trim();
        if (!/^[-A-Za-z0-9\s;:,.#%()+_\/]*$/.test(s)) return null; // 引号、@、{ } 等一律拒绝
        if (/expression\s*\(/i.test(s) || /url\s*\(/i.test(s)) return null;
        return s;
    }

    function buildTag(name, attrs, selfClose) {
        var def = TAG_WHITELIST[name];
        if (!def) return null;
        var parts = ['<' + name];
        def.attrs.forEach(function (k) {
            if (!Object.prototype.hasOwnProperty.call(attrs, k)) return;
            var v = decodeEntities(attrs[k]);   // id="s&lt;U" 还原成 s<U，锚点才能对上 #s%3CU
            if (k === 'href') { v = safeHref(v); if (v === null) return; }
            else if (k === 'src') { v = safeSrc(v); if (v === null) return; }
            else if (k === 'style') { v = safeStyle(v); if (v === null) return; }
            else if (BOOLEAN_ATTRS[k]) {
                if (v !== '' && v.toLowerCase() !== k) return;
                parts.push(' ' + k);
                return;
            }
            parts.push(' ' + k + '="' + esc(v) + '"');
        });
        if (selfClose && VOID_TAGS[name]) parts.push(' /');
        parts.push('>');
        return parts.join('');
    }

    /* ======================================================================
       4. 占位符工具
       ====================================================================== */
    function putToken(bag, seq, raw) {
        var n = seq.n++;
        bag[n] = raw;
        return 'ZZHTMLSEG' + n + 'ZZ';
    }

    function substituteTokens(html, bag) {
        return html.replace(/ZZHTMLSEG(\d+)ZZ/g, function (m, i) {
            return Object.prototype.hasOwnProperty.call(bag, i) ? bag[i] : m;
        });
    }

    /* 行内标签掩码：只认白名单标签，其它 <...> 原样保留（交给 markdown-it 转义） */
    function maskInlineHtml(str, bag, seq) {
        TAG_RE.lastIndex = 0;
        return str.replace(TAG_RE, function (m, slash, nameRaw, attrsRaw, selfClose) {
            var name = nameRaw.toLowerCase();
            if (!TAG_WHITELIST[name]) return m;
            if (slash === '/') return putToken(bag, seq, '</' + name + '>');
            var html = buildTag(name, parseAttrs(attrsRaw), selfClose === '/');
            return html === null ? m : putToken(bag, seq, html);
        });
    }

    /* 让 markdown-it 自己判定哪些行是代码块（围栏 / 缩进代码），比手写围栏状态机可靠：
       存档里有「在列表项里开围栏、没写收尾」的残缺块，容器结束时围栏被隐式闭合，
       手写状态机会误把后面的 <details> 当代码吃掉。 */
    function collectCodeRanges(md, src) {
        var ranges = [];
        try {
            var tokens = md.parse(src, {});
            tokens.forEach(function (t) {
                if ((t.type === 'fence' || t.type === 'code_block') && t.map) ranges.push(t.map);
            });
        } catch (e) {
            /* 解析失败就当作没有代码块，宁可多掩码也不要漏掩码 */
        }
        return ranges;
    }

    function inCodeRanges(ranges, lineIdx) {
        for (var i = 0; i < ranges.length; i++) {
            if (lineIdx >= ranges[i][0] && lineIdx < ranges[i][1]) return true;
        }
        return false;
    }

    function maskInlineHtmlLines(src, bag, seq, md) {
        var lines = src.split('\n');
        var ranges = collectCodeRanges(md, src);
        for (var i = 0; i < lines.length; i++) {
            if (inCodeRanges(ranges, i)) continue; // 代码块内部保持原样
            lines[i] = maskInlineHtml(lines[i], bag, seq);
        }
        return lines.join('\n');
    }

    /* 取消公共缩进：<details> 常被缩进在列表项里，正文要脱掉那层缩进才能正常解析 */
    function dedent(s) {
        var lines = s.split('\n');
        var min = Infinity;
        lines.forEach(function (l) {
            if (!/\S/.test(l)) return;
            var n = /^[ \t]*/.exec(l)[0].length;
            if (n < min) min = n;
        });
        if (!isFinite(min) || min <= 0) return s;
        var re = new RegExp('^[ \\t]{0,' + min + '}');
        return lines.map(function (l) { return l.replace(re, ''); }).join('\n');
    }

    /* 单行内容（summary 文本）按行内 markdown 渲染，白名单标签同样先掩码再回填 */
    function renderInlineContent(text, md, codeBag, bag, seq) {
        var masked = maskInlineHtml(text, bag, seq);
        masked = unmaskCode(masked, codeBag);
        var html = md.renderInline(masked.trim());
        return substituteTokens(html, bag);
    }

    /* 一个 <details> 块：拆出 <summary>，正文按独立 markdown 渲染 */
    function renderDetails(openTag, inner, md, codeBag, bag, seq) {
        var om = /^<details((?:\s[^<>]*)?)>$/.exec(openTag);
        var openHtml = buildTag('details', parseAttrs(om ? om[1] : ''), false) || '<details>';

        var summaryHtml = '';
        var body = inner;
        var sm = /<summary(?:\s[^<>]*)?>([\s\S]*?)<\/summary>/.exec(inner);
        if (sm) {
            summaryHtml = '<summary>' + renderInlineContent(sm[1], md, codeBag, bag, seq) + '</summary>';
            body = inner.slice(0, sm.index) + inner.slice(sm.index + sm[0].length);
        } else {
            // 容忍只写 <summary> 忘了 </summary> 的存档（实测 ch5 有一处）
            var so = /<summary(?:\s[^<>]*)?>/.exec(inner);
            if (so) {
                var lineEnd = inner.indexOf('\n', so.index);
                if (lineEnd === -1) lineEnd = inner.length;
                summaryHtml = '<summary>' + renderInlineContent(
                    inner.slice(so.index + so[0].length, lineEnd), md, codeBag, bag, seq
                ) + '</summary>';
                body = inner.slice(0, so.index) + inner.slice(lineEnd);
            }
        }

        body = maskInlineHtmlLines(body, bag, seq, md); // 正文里的 <br> <b> <span style> 等
        body = unmaskCode(body, codeBag);               // 落在 details 里的代码块占位符
        body = dedent(body);
        var bodyHtml = md.render(body);
        bodyHtml = substituteTokens(bodyHtml, bag);

        if (!summaryHtml) summaryHtml = '<summary>展开</summary>';
        return openHtml + summaryHtml +
            '<div class="md-details__body">' + bodyHtml + '</div></details>';
    }

    /* ======================================================================
       5. <details> 块扫描
       ----------------------------------------------------------------------
       实测存档里的形态：
       * `<details>` 与 `</details>` 各占一行，中间是 summary + 代码块/公式/列表；
       * `<details><summary>证</summary>` 也常见（同一行）；
       * 有 30+ 处忘了写 </details>，按「下一个 <details> / 外层列表项 / 标题」
         处自动截断，避免把后续正文整段吞进折叠块；
       * 全部出现在行首，不会和行内文字混排。
       ====================================================================== */
    var STOP_MARKER_RE = /^ {0,3}(?:[-*+]\s|\d+\.\s|#{1,6}\s|<a\b|<details\b)/;

    function maskDetails(src, bag, seq, md, codeBag) {
        var lines = src.split('\n');
        var out = [];
        var ranges = collectCodeRanges(md, src);
        var i = 0;
        while (i < lines.length) {
            var line = lines[i];
            if (inCodeRanges(ranges, i)) { // 代码块内部（含围栏 / 缩进代码）保持原样
                out.push(line);
                i++;
                continue;
            }
            var pos = line.indexOf('<details');
            var openMatch = pos === -1 ? null : /^<details(?:\s[^<>]*)?>/.exec(line.slice(pos));
            if (!openMatch) {
                out.push(line);
                i++;
                continue;
            }
            var openEnd = pos + openMatch[0].length;

            // 同一行就闭合的 <details>…</details>
            var closeAt = line.indexOf('</details>', openEnd);
            if (closeAt !== -1) {
                var innerSame = line.slice(openEnd, closeAt);
                var rawSame = renderDetails(openMatch[0], innerSame, md, codeBag, bag, seq);
                out.push(line.slice(0, pos) + putToken(bag, seq, rawSame) +
                    line.slice(closeAt + '</details>'.length));
                i++;
                continue;
            }

            // 找闭合行（跳过代码块内部）；找不到时按「下一个 details / 外层块标记」截断
            var k = i + 1, closePos = -1, stopAt = -1;
            while (k < lines.length) {
                if (inCodeRanges(ranges, k)) { k++; continue; }
                var l = lines[k];
                var cp = l.indexOf('</details>');
                if (cp !== -1) { closePos = cp; break; }
                if (STOP_MARKER_RE.test(l)) { stopAt = k; break; }
                k++;
            }

            var parts = [line.slice(openEnd)];
            var endIdx = closePos !== -1 ? k : (stopAt !== -1 ? stopAt : lines.length);
            for (var q = i + 1; q < endIdx; q++) parts.push(lines[q]);
            var inner = parts.join('\n');
            var raw = renderDetails(openMatch[0], inner, md, codeBag, bag, seq);
            out.push(line.slice(0, pos) + putToken(bag, seq, raw));
            if (closePos !== -1) {
                var suffix = lines[k].slice(closePos + '</details>'.length);
                if (suffix.trim()) out.push(suffix);
                i = k + 1;
            } else {
                i = endIdx;
            }
        }
        return out.join('\n');
    }

    /* ======================================================================
       6. \newcommand 收集为 KaTeX macros 表
       ----------------------------------------------------------------------
       直接把定义命令留在公式里会踩两个坑：KaTeX 每次 render 的宏不共享，且
       \newcommand{\not} 想覆盖内建命令会报 "use \renewcommand"。
       改为解析成 macros 选项：既跨公式生效，又能覆盖内建宏，还支持 #1 参数。
       ====================================================================== */
    function scanNewcommands(tex, macros) {
        var re = /\\(?:newcommand|renewcommand)\*?/g, m;
        while ((m = re.exec(tex)) !== null) {
            var start = m.index;
            var p = tex.indexOf('{', start);
            if (p === -1 || p - start > 24) continue;
            var nameEnd = matchBrace(tex, p);
            if (nameEnd === -1) continue;
            var name = tex.slice(p + 1, nameEnd);   // 形如 \U
            var q = nameEnd + 1;
            if (tex[q] === '[') {                    // 可选参数个数 [1]
                var rb = tex.indexOf(']', q);
                if (rb !== -1) q = rb + 1;
            }
            var b = tex.indexOf('{', q);
            if (b === -1 || b - q > 8) continue;
            var bodyEnd = matchBrace(tex, b);
            if (bodyEnd === -1) continue;
            macros[name] = tex.slice(b + 1, bodyEnd); // 后者覆盖前者
            re.lastIndex = bodyEnd + 1;
        }
    }

    function matchBrace(s, open) {
        var depth = 0;
        for (var i = open; i < s.length; i++) {
            if (s[i] === '\\') { i++; continue; }
            if (s[i] === '{') depth++;
            else if (s[i] === '}') { depth--; if (depth === 0) return i; }
        }
        return -1;
    }

    function stripNewcommands(tex) {
        var re = /\\(?:newcommand|renewcommand)\*?/g, m;
        var out = '', last = 0;
        while ((m = re.exec(tex)) !== null) {
            var p = tex.indexOf('{', m.index);
            if (p === -1 || p - m.index > 24) continue;
            var nEnd = matchBrace(tex, p);
            if (nEnd === -1) continue;
            var q = nEnd + 1;
            if (tex[q] === '[') { var rb = tex.indexOf(']', q); if (rb !== -1) q = rb + 1; }
            var b = tex.indexOf('{', q);
            if (b === -1 || b - q > 8) continue;
            var bEnd = matchBrace(tex, b);
            if (bEnd === -1) continue;
            out += tex.slice(last, m.index);
            last = bEnd + 1;
            re.lastIndex = last;
        }
        return out + tex.slice(last);
    }

    /* ======================================================================
       7. 主流程
       ====================================================================== */
    function assemble(text, md, opts) {
        opts = opts || {};
        var segs = [];
        var codeBag = [];
        var htmlBag = {};
        var seq = { n: 0 };

        var src = maskCode(text, codeBag);
        src = extractMath(src, segs, opts.noMath);
        src = maskDetails(src, htmlBag, seq, md, codeBag);
        src = maskInlineHtmlLines(src, htmlBag, seq, md);
        src = unmaskCode(src, codeBag);

        var html = md.render(src);
        html = substituteTokens(html, htmlBag);

        var macros = {};
        if (!opts.noMath) {
            segs.forEach(function (s) {
                if (s.kind === 'block') scanNewcommands(s.tex, macros);
            });
            segs.forEach(function (s) {
                if (s.kind !== 'block') return;
                s.tex = stripNewcommands(s.tex).trim();  // 纯定义块置空，restoreMath 会跳过
            });
        }

        return { html: html, segs: segs, macros: macros };
    }

    return {
        assemble: assemble
    };
});
