"""Whether one rule says less than another, and what less: from their trees, without the author's help. A rule the contract broke and the weaker one that was then
proved in its place have to stand side by side on the page: alone, the weaker one reads like a promise kept, and is the measure of a flaw."""
from __future__ import annotations

import json

import lang
import say

Key = str


def linear(x) -> tuple[dict[Key, int], int]:
    """A number as (what it adds up, with its factor; the constant)."""
    if isinstance(x, dict):
        k = next(iter(x))
        if k == "lit":
            return {}, x[k]["n"]
        if k == "add":
            (p, m), (q, n) = linear(x[k]["a"]), linear(x[k]["b"])
            return {t: v for t in p | q if (v := p.get(t, 0) + q.get(t, 0))}, m + n
        if k == "mul":
            (p, m), (q, n) = linear(x[k]["a"]), linear(x[k]["b"])
            if not p or not q:
                (p, m), c = ((q, n), m) if not p else ((p, m), n)
                return {t: v * c for t, v in p.items() if v * c}, m * c
    return {json.dumps(x, sort_keys=True): 1}, 0


def compared(c) -> tuple[str, dict[Key, int], int] | None:
    """`a <= b` as (le, the terms of `a - b`, its constant): the terms and the constant together are at most 0; `=` likewise, with its first factor positive."""
    if not isinstance(c, dict) or next(iter(c)) not in ("le", "eq"):
        return None
    k = next(iter(c))
    (p, m), (q, n) = linear(c[k]["a"]), linear(c[k]["b"])
    t = {x: v for x in p | q if (v := p.get(x, 0) - q.get(x, 0))}
    if k == "eq" and t and t[min(t)] < 0:
        return k, {x: -v for x, v in t.items()}, n - m
    return k, t, m - n


def bare(c) -> tuple[bool, object]:
    """An atom, and whether it speaks of every message sent; the message a field belongs to is said again by its name, and left out."""
    if isinstance(c, dict) and "everySent" in c:
        return True, bare(c["everySent"]["c"])[1]
    if isinstance(c, lang.Implicit):
        return False, bare(c["and"]["b"])[1]
    return False, c


def disjuncts(c) -> list:
    return disjuncts(c["or"]["a"]) + disjuncts(c["or"]["b"]) if isinstance(c, dict) and "or" in c else [c]


def atom(new, old) -> dict | None:
    """What `new` says less than `old`: {"how": "same"}, {"how": "moved", "by": n}, {"how": "bound", "by": n} (an equation become a bound), {"how": "or"}."""
    (en, a), (eo, b) = bare(new), bare(old)
    if en != eo:
        return None
    x, y = compared(a), compared(b)
    if json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True) or x is not None and x == y:
        return {"how": "same"}
    if x and y and x[0] == "le" and x[1]:
        for s in (1, -1) if y[0] == "eq" else (1,):
            if x[1] == {t: s * v for t, v in y[1].items()} and x[2] <= s * y[2]:
                by = s * y[2] - x[2]
                return {"how": "bound" if y[0] == "eq" else "moved", "by": by}
    if len(disjuncts(a)) > len(disjuncts(b)) and any(json.dumps(b, sort_keys=True) == json.dumps(d, sort_keys=True) for d in disjuncts(a)):
        return {"how": "or"}
    return None


def pieces(c) -> list:
    """A condition taken for granted, one by one."""
    if c == "tru":
        return []
    if isinstance(c, dict) and "and" in c and not isinstance(c, lang.Implicit):
        return pieces(c["and"]["a"]) + pieces(c["and"]["b"])
    return [c]


def weaker(new: lang.Rule, old: lang.Rule) -> dict | None:
    """What `new` says less than `old`, or None if it is no weaker form of it: {"moved": [n], "bound": [n], "or": bool, "only when": [conditions], "dropped": [conditions]}."""
    said, was = say.conjuncts(new.concl), say.conjuncts(old.concl)
    kept: dict[int, dict] = {}
    for i, o in enumerate(was):
        hits = [h for n in said if (h := atom(n, o))]
        if hits:
            kept[i] = min(hits, key=lambda h: (h["how"] != "same", h.get("by", 0)))
    if not kept:
        return None
    text = [json.dumps(bare(p)[1], sort_keys=True) for p in pieces(old.premise)]
    # (the message a field of the conclusion speaks of is a premise by itself)
    more = [p for p in pieces(new.premise) if json.dumps(bare(p)[1], sort_keys=True) not in text]
    less = [p for p in pieces(old.premise) if json.dumps(bare(p)[1], sort_keys=True) not in [json.dumps(bare(q)[1], sort_keys=True) for q in pieces(new.premise)]]
    dropped = [o for i, o in enumerate(was) if i not in kept]
    r = {"moved": sorted({h["by"] for h in kept.values() if h["how"] == "moved"}), "bound": sorted({h["by"] for h in kept.values() if h["how"] == "bound"}), "or": any(h["how"] == "or" for h in kept.values()),
         "only when": more, "dropped": dropped}
    changed = r["moved"] or r["bound"] or r["or"]
    if not changed and less:
        # (the same conclusion under another premise: no weaker form, another rule)
        return None
    return r if changed or more or dropped else None
