"""The page of `contract-check --standard` (standard_page.py) as one HTML file that needs nothing else, in English and in
Russian: the answers first, the details folded under them."""

from __future__ import annotations

import html
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "contract-map"))
import standard_page  # noqa: E402

CSS = """
:root { color-scheme: light dark; --bg: #fbfbf9; --fg: #1d1f21; --dim: #5d6469; --line: #d9dbd6; --card: #ffffff;
  --proved: #1c6b3a; --if: #5f6300; --open: #8a4b00; --unseen: #5d6469; }
@media (prefers-color-scheme: dark) { :root { --bg: #16181a; --fg: #e8e8e4; --dim: #a0a6aa; --line: #34383b; --card: #1e2123;
  --proved: #7fd19b; --if: #cfd06a; --open: #f0b264; --unseen: #a0a6aa; } }
body { background: var(--bg); color: var(--fg); font: 17px/1.55 system-ui, sans-serif; margin: 0 auto; max-width: 46rem; padding: 2rem 1.1rem 4rem;
  overflow-wrap: anywhere; }
h1 { font-size: 1.6rem; line-height: 1.25; } h2 { font-size: 1.25rem; margin-top: 2.2rem; } h3 { font-size: 1.05rem; margin: 1.6rem 0 .3rem; }
table { border-collapse: collapse; width: 100%; } td, th { border-bottom: 1px solid var(--line); padding: .55rem .6rem .55rem 0; text-align: left;
  vertical-align: top; }
code { font: .88em ui-monospace, monospace; } sub { color: var(--dim); font-size: .78em; vertical-align: baseline; }
.proved { color: var(--proved); } .if { color: var(--if); } .open { color: var(--open); } .unseen { color: var(--unseen); }
details { border-top: 1px solid var(--line); margin-top: 2rem; padding-top: 1rem; } summary { cursor: pointer; font-weight: 600; }
nav { color: var(--dim); float: right; } hr { display: none; } [hidden] { display: none; }
"""

SCRIPT = """
const show = l => { for (const m of document.querySelectorAll('main')) m.hidden = m.lang !== l; document.documentElement.lang = l; };
for (const a of document.querySelectorAll('nav a')) a.onclick = e => { e.preventDefault(); show(a.dataset.l); };
show((navigator.language || 'en').startsWith('ru') ? 'ru' : 'en');
"""


def inline(s: str, labels: dict) -> str:
    """Bold, code and <sub> of a line; every other sign as it is."""
    out = []
    for i, x in enumerate(re.split(r"`([^`]*)`", s)):
        x = html.escape(x, quote=False)
        out.append(f"<code>{x}</code>" if i % 2 else x.replace("&lt;sub&gt;", "<sub>").replace("&lt;/sub&gt;", "</sub>"))

    def bold(m: re.Match) -> str:
        c = labels.get(m[1].rstrip("."))
        return f'<strong class="{c}">{m[1]}</strong>' if c else f"<strong>{m[1]}</strong>"
    return re.sub(r"\*\*(.+?)\*\*", bold, "".join(out))


def body(md: str, labels: dict) -> str:
    """The Markdown the pages are written in: headings, lists of two levels, tables, paragraphs."""
    out, depth, table, folded = [], 0, False, False
    for line in md.splitlines():
        m = re.match(r"( *)- (.*)", line)
        level = 0 if not m else 2 if m[1] else 1
        while depth > level:
            out.append("</ul>"); depth -= 1
        while depth < level:
            out.append("<ul>"); depth += 1
        if table and not line.startswith("|"):
            out.append("</table>"); table = False
        if m:
            out.append(f"<li>{inline(m[2], labels)}</li>")
        elif line.startswith("|"):
            if re.fullmatch(r"\|[-:| ]+\|", line):
                continue
            tag = "td" if table else "th"
            if not table:
                out.append("<table>"); table = True
            out.append("<tr>" + "".join(f"<{tag}>{inline(c.strip(), labels)}</{tag}>" for c in line.strip("|").split("|")) + "</tr>")
        elif line == "---":
            out.append("<details><summary>@@MORE@@</summary>"); folded = True
        elif h := re.match(r"(#+) (.*)", line):
            out.append(f"<h{len(h[1])}>{inline(h[2], labels)}</h{len(h[1])}>")
        elif line:
            out.append(f"<p>{inline(line, labels)}</p>")
    out += ["</ul>"] * depth + (["</table>"] if table else []) + (["</details>"] if folded else [])
    return "\n".join(out)


def page(r: dict) -> str:
    import standard_answers
    mains = []
    for lang, more, other in (("en", "The details: every statement with its rule", "Русский"), ("ru", "Подробности: каждое утверждение с его правилом", "English")):
        md = standard_page.page(r, lang)
        labels = {standard_answers.label(v, t): v for v in ("proved", "if", "open", "unseen") for t in ("", *standard_answers.TOPICS)}  # (in the language `page` has just set)
        to = "ru" if lang == "en" else "en"
        mains.append(f'<main lang="{lang}">\n<nav><a href="#" data-l="{to}">{other}</a></nav>\n' + body(md, labels).replace("@@MORE@@", more) + "\n</main>")
    return (f'<!DOCTYPE html>\n<html lang="en">\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f"<title>{html.escape(r['name'])}: what is proved</title>\n<style>{CSS}</style>\n" + "\n".join(mains) + f"\n<script>{SCRIPT}</script>\n</html>\n")


if __name__ == "__main__":
    # standard_html.py RESULT.standard.json: the page again
    print(page(json.load(open(sys.argv[1]))))
