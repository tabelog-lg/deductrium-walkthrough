# 攻略存档 · 维护规则

> 本仓库把原站 `deductrium/walkthrough/` **整个提到仓库根目录**，
> 因此下文中所有路径都相对仓库根；其余规则与原站完全一致。

# 攻略存档 · Deductrium

攻略文章的原文链接、Markdown 历史存档，以及每篇文章的中心页。
主页与各中心页**全部由脚本生成**，新增存档后不用手工改任何 HTML。

> **仓库内所有文件名都是 ASCII。** 中文只出现在文件内容（HTML 正文、JSON 配置、Markdown 正文）里。
> 每次运行 `gen_walkthrough.py` 都会把新放进来的中文名文件批量改成短 ASCII 代号。

## 目录

```

├── index.html        攻略存档主页（生成）
├── names.json        ★ 中文文档名 → ASCII 文件代号（文件名规范的单一来源）
├── articles.json     文章配置：显示名 / 原文网页链接 / 说明 / 静态文档
├── archives/         [代号]_[13位毫秒时间戳].md   ← 参与历史记录
├── static/           [代号].md                    ← 静态文档，不参与历史记录
├── docs/             [代号].html（生成，一篇一个中心页）
└── README.md         本文件
```

原站 `deductrium/index.html` 的「📘 攻略」区块里有通向本页的入口（外链）。

## 文件名规范：批量改名

运行

```bash
python3 scripts/gen_walkthrough.py
```

脚本第一件事就是扫描 `archives/` 与 `static/` 下的 `.md`，按 `names.json` 把文件重命名：

| 放进来的文件名 | 自动改成 |
| --- | --- |
| `Deductrium 攻略第一章 命题逻辑_1784452200000.md` | `ch1_1784452200000.md` |
| `附录_1788248400000.md` | `appendix_1788248400000.md` |
| `Fin 自等价数与阶乘.md` | `fin.md` |
| `Deductrium 当前版本 94_96 全可达成就从零复现路线.md` | `route94.md` |

生成的中心页也用代号命名：`docs/ch1.html`、`docs/appendix.html`。

**"有更新就识别那些再改"**：脚本幂等，每次运行都重新扫描，所以下面几种更新都会被自动识别，不需要额外操作：

- 又放进一批中文名存档（同一篇的新时间戳）→ 改名并追加到该篇历史；
- 放进一个 `names.json` / `articles.json` 里都没有的全新中文文档名 → 自动分配 `doc-<hash8>` 代号、写回 `names.json`、生成对应中心页；
- 静态 `.md` 被换回中文名 → 自动改回代号名；
- **修改了 `names.json` 里的代号**（例如 `ch1` 改成 `sec1`）→ 旧代号的文件会批量迁移到新代号，中心页同步改名，旧页面自动清理。

`--check` 只报告待改名 / 待生成的文件，**不改名、不写文件**：

```bash
python3 scripts/gen_walkthrough.py --check
```

改名冲突时（目标文件已存在且内容不同）脚本会跳过并给出警告，不会覆盖任何文件；内容完全相同的重复文件会被自动删除。

## 代号对照表

`names.json` 的 `archives`（历史文档）与 `static`（静态文档）两张表：

| 中文文档名（`slug`） | 代号（`code`） | 用途 |
| --- | --- | --- |
| `Deductrium 攻略第一章 命题逻辑` | `ch1` | 历史存档 |
| `Deductrium 攻略第二章 一阶逻辑` | `ch2` | 历史存档 |
| `Deductrium 攻略第三章 皮亚诺算数(PA)` | `ch3` | 历史存档 |
| `Deductrium 攻略第四章 ZFC(策梅洛-弗兰克尔集合论加选择公理)` | `ch4` | 历史存档 |
| `Deductrium 攻略第五章 数系` | `ch5` | 历史存档 |
| `Deductrium 攻略第六章 类型论Σ依赖和前后` | `ch6` | 历史存档 |
| `Deductrium 攻略第七章 类型论W良基树前后` | `ch7` | 历史存档 |
| `Deductrium 攻略第八章 同伦类型论(第1部分)` | `ch8a` | 历史存档 |
| `Deductrium 攻略第八章 同伦类型论(第2部分)` | `ch8b` | 历史存档 |
| `附录` | `appendix` | 历史存档 |
| `Fin 自等价数与阶乘` | `fin` | 静态文档 |
| `Deductrium 当前版本 94_96 全可达成就从零复现路线` | `route94` | 静态文档 |
| `良序定理攻略-完整版` | `wellorder` | 静态文档 |

> `slug` 是**逻辑标识**（存在 JSON 里、用于分组和显示），不再是文件名前缀；文件名前缀是 `code`。
> 想换更合心意的短名，直接编辑 `names.json` 的 value 再重跑脚本即可。

`names.json` 另外还有两个**只读说明**键，生成脚本会读它们、但不会写回：

| 键 | 内容 | 谁在用 |
| --- | --- | --- |
| `fileFormats` | 各类文件的文件名格式：`archives/[代号]_[13位毫秒时间戳].md`、`static/[代号].md`、`docs/[代号].html` | 主页表格里小字的 `title` 提示；缺字段时回落到脚本内置的同名默认值 |
| `fileNames` | `archives` / `static` 两张「中文文档名 → **替换后的文件名**」表，历史存档用 `<13位毫秒时间戳>` 占位 | 主页 `title` 提示；`articles.json` 的静态条目没写 `file` 时，从 `fileNames.static` 取文件名；`check_records()` 用它核对与 `archives` / `static` 代号是否一致 |

改名后两张表会跟代号对不上，脚本会在 stderr 打 `!` 警告（例如 `fileNames.archives「…」= archives/ch1_… 与代号 ch9 不一致`），改表或改代号即可。

## 主页布局

- **上半部分**：攻略文章总览表 —— 文章名、原文网页链接、最新存档（时间 + 字符数 + 下载）、存档份数、中心页入口；表格里的小字显示 `archives/<代号>_*.md`。紧接一个「📎 静态文档」小节，逐条列出全部静态 `.md` 的原文链接与查看 / 下载链接；静态文档的原文网页**数量不定、可以是 0 个**（0 个时该位置显示「—」）。
- **下半部分**：各文档中心页卡片；静态文档用虚线卡片直接链接到 `.md`，明确标注「静态文档 · 不参与历史记录」。若某静态条目已登记但 `.md` 还没放进仓库，条目显示「待加入」且不给会 404 的链接。

## 中心页内容

每篇历史文档一个页面，按修改时间倒序列出全部历史记录：

| 列 | 口径 |
| --- | --- |
| 修改时间 | 取文件名末尾的 **13 位毫秒级 Unix 时间戳**，换算为 **UTC+8**，格式如 `2026年7月19日 17:10`（月/日/时不补零，分钟补两位） |
| 文件字符数 | 按 UTF-8 解码后的 **Unicode 字符数**，`len(text)`，含换行与空白字符；`\r\n` 计 2 个字符；UTF-8 BOM 不计入 |
| 文件 | 查看 `.md` 原文 / 下载 |

> 时间完全来自**文件名**，不是文件系统的 mtime —— 这样 git clone 后 mtime 变化也不会影响页面结果，结果可复现。

存档份数超过 100 时，表格里的「N 份」圆框也不会换行：`assets/walkthrough.css` 中 `.wk-pill`、`.col-count`、`.wk-card__foot`、`.wk-meta__item .v` 均设置了 `white-space: nowrap`，存档数列宽留到 104px。

## 文件命名

```
[代号]_[13位毫秒时间戳].md
```

例如 `ch1_1784452200000.md` → `2026年7月19日 17:10`。

- 代号来自 `names.json`，必须全 ASCII；推荐 `[a-z0-9-]`，避免路径分隔符。
- 时间戳必须是恰好 13 位数字；不符合命名或时间戳非法的文件会被跳过并在生成时给出提示。
- 同一代号 + 不同时间戳 = 同一篇文章的多个历史版本。
- 也可以直接放中文名文件（`[中文文档名]_[13位时间戳].md`），脚本会在运行时自动改名；长期来看建议直接用代号名，少一次变更。

生成毫秒时间戳：

```bash
# Python：把 UTC+8 的 2026-07-19 17:10 转成 13 位时间戳
python3 -c "from datetime import datetime,timezone,timedelta; print(int(datetime(2026,7,19,17,10,tzinfo=timezone(timedelta(hours=8))).timestamp()*1000))"
# 或者取当前时间
python3 -c "import time; print(int(time.time()*1000))"
```

## 静态文档（不参与历史记录）

`static/` 下每篇静态文档只有一份 `.md`，文件名是 `[代号].md`（**没有时间戳**）：

| 中文文档名 | 文件名 | 原文网页数 | 说明 |
| --- | --- | --- | --- |
| `Fin 自等价数与阶乘` | `static/fin.md` | 1 | |
| `Deductrium 当前版本 94_96 全可达成就从零复现路线` | `static/route94.md` | 2 | 原文分 (1)(2) 两篇 |
| `良序定理攻略-完整版` | `static/wellorder.md` | 0 | 完整汇编，没有独立的原文网页 |

因为文件名里没有时间戳，它们不进 `archives/`、不生成中心页、不出现在历史记录统计里；
主页仍保留指向这些文件的「在线查看 / 下载」链接，以及各自的原文网页链接。

> 原文网页**数量不定，0 个也合法**：`articles.json` 的 `urls` 写空数组（或干脆不写）时，主页该位置显示「—」。
> `route94` 里的数字与原来文件名中的 `94_96` 已无关；静态文件单独放在 `static/`，扫描器只看 `archives/` 里带 13 位时间戳的文件，双重隔离。

**新增一篇静态文档**（以「良序定理攻略-完整版」为例）只动两个 JSON：

1. `names.json` → `static` 加 `"良序定理攻略-完整版": "wellorder"`，`fileNames.static` 加 `"良序定理攻略-完整版": "static/wellorder.md"`（可选，但这样改名目标就固定了）；
2. `articles.json` → `static` 加一条 `{slug, name, file: "wellorder.md", urls: [], note}`；
3. 把 `.md`（中文名或 `wellorder.md` 都行）放进 `static/`，运行生成脚本 —— 文件名会被规范成 `static/wellorder.md`，主页同步出现该条目。

如果条目先登记、文件还没放进来，加 `"planned": true`：主页显示「待加入：文件还没放进 static/」，不给会 404 的查看 / 下载链接。

> 静态文档必须**两边都登记**：`names.json` 给代号、`articles.json` 给条目。只登记一边时主页不会显示它，
> 脚本会把这种情况作为警告打到 stderr（`静态文档「…」只在 names.json 里，articles.json 的 static 没有条目` /
> `static/xxx.md 已存在，但 articles.json 的 static 没有对应条目`）。

## articles.json

```json
{
  "articles": [
    {
      "slug": "Deductrium 攻略第一章 命题逻辑",
      "name": "第一章 命题逻辑",
      "url": "https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw",
      "note": "命题逻辑入门、宏录制与双重否定"
    }
  ],
  "static": [
    {
      "slug": "Fin 自等价数与阶乘",
      "name": "Fin 自等价数与阶乘",
      "file": "fin.md",
      "urls": ["https://hedgedoc.envs.net/qMcJimEyTuCbkUWFjPBenA"],
      "note": "静态文档，不参与历史记录"
    }
  ]
}
```

| 字段 | 所属 | 说明 |
| --- | --- | --- |
| `slug` | 两者 | 中文文档名，逻辑标识，必须和 `names.json` 的 key 一致 |
| `name` | 两者 | 页面上显示的文章名（可含 `/` 等不适合做文件名的字符） |
| `url` | articles | 攻略原文的在线地址；留空则该列显示「—」 |
| `note` | 两者 | 卡片 / 静态条目上的一句说明，可留空 |
| `file` | static | `static/` 下的 ASCII 文件名；**缺省时取 `names.json` 的 `fileNames.static`** |
| `urls` | static | 原文链接数组，**数量不定、可以为 0 个**：0 个显示「—」，1 个显示「原文网页」，n 个显示「原文 (1)(2)…」 |
| `planned` | static | 可选。`true` = 条目先登记、`.md` 还没放进来 → 主页显示「待加入」，不给会 404 的查看 / 下载链接 |

`articles` 里没写的文档名，只要 `archives/` 里有对应 `.md`，也会被**自动发现**并生成中心页。`static` 列表里的项永远不生成中心页；之前误生成的静态中心页会在下次运行时自动清理。静态文档要同时出现在 `names.json`（代号）与 `articles.json`（`static` 条目）里，缺一边主页就不显示，脚本会在 stderr 警告。生成脚本只读这两个 JSON，文档清单、文件名、原文链接都不硬编码在脚本里。

## 新增 / 删除存档

**本地**：把 `.md` 放进 `archives/`（中文名或代号名都行），或删掉某份，然后：

```bash
python3 scripts/gen_walkthrough.py
```

提交 `archives/`、`static/`、`names.json` 与生成出来的 `index.html`、`docs/` 即可。

**线上**：push 到 `main` 时 `.github/workflows/walkthrough.yml` 会自动运行生成脚本，`git add -A 仓库根` 把**改名后的文件、names.json、生成页面一起提交**回仓库，无需本地操作。需要在仓库 Settings → Actions 里允许 workflow 拥有 `contents: write` 权限；若 `main` 有分支保护，请允许 GitHub Actions 推送，或改用本地生成 + 手动提交。

生成脚本是幂等的：会更新已有页面，并清理已删除文章 / 旧代号遗留的孤儿中心页。

## 关于当前附带的存档

本仓库的 `archives/` 里是 10 篇文档的**全部历史存档**（全部已规范成 ASCII 代号名，按篇分组、每份带自己的 13 位时间戳）；
`static/` 下是 3 篇静态文档（`fin` / `route94` / `wellorder`）。
文章配置里的原文链接取自 `deductrium/index.html` 的「📘 攻略」区块。

要整体替换时，删掉 `archives/` 下旧的 `.md`，放入自己的
`[代号]_[13位时间戳].md`（或中文名文件让脚本自动改），按需调整 `articles.json` / `names.json`（含 `fileNames`），重新运行生成脚本即可。

## 关于 `.nojekyll`

仓库根目录放了 `.nojekyll`，让 GitHub Pages 跳过 Jekyll、按纯静态文件发布，
避免 `.md` 存档被 Jekyll 当成页面源处理。"查看 .md" 链接能否在浏览器内直接显示取决于
浏览器对 Markdown 文件 MIME 类型的处理；需要保存时用旁边的「下载 ↓」。

## 相关文件

- `scripts/gen_walkthrough.py` —— 文件名规范化 + 生成逻辑与 HTML 模板
- `scripts/shell_common.py` —— 全站顶栏 / 面包屑 / 页脚模板（与 `sync-shell.py` 共用）
- `assets/walkthrough.css` —— 本栏目样式
