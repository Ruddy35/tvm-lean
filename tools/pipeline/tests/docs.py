"""What the author of rules is given is in the language: the example of LANGUAGE.md and those of SKILL.md are parsed.

    python3 tools/pipeline/tests/docs.py"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import lang  # noqa: E402

HEADS = ["data guard : address fixed authority heir : address unlock : uint32 end messages claim = 1 { } delay = 2 { to : uint32 }",
         "data sold : uint32 price : coins owner : address end messages buy = 1 { count : uint32 }"]


def blocks(text: str) -> list[str]:
    return [b for b in re.findall(r"(?:^    .*\n|^\n)+", text, re.M) if b.strip()]


skill = HERE.parent / "skill"
texts = [blocks((skill / "LANGUAGE.md").read_text())[0]]
texts += [h + "\n" + b for h, b in zip(HEADS, blocks((skill / "SKILL.md").read_text()))]
assert len(texts) == 3
for t in texts:
    f = lang.parse(t)
    print("ok", len(f.slots), "fields,", len(f.messages), "messages,", len(f.rules), "rules")
