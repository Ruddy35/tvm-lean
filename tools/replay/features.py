"""What a transaction exercises, as a list of words: the kinds and modes of its actions (from the action list the
C++ emulator returns), the forms of its message and of the state it carries, the account's own state. `report.py`
counts the cases of every word; the rare ones show what a sample does and does not cover."""
from blocks import describe, message_op  # noqa: F401
from cells import dict_items, parse  # noqa: F401

SEND, SET_CODE, RESERVE, LIBRARY_ACTION = 0x0ec3c86d, 0xad4de08e, 0x36e6b809, 0x26fa1dd4


def skip_address(s, out, who):
    t = s.uint(2)
    if t == 0:
        return None
    if t == 1:
        s.uint(s.uint(9))
        return None
    if s.uint(1):
        n = s.uint(5)
        s.uint(n)
        out.add("%s: anycast" % who)
    if t == 2:
        return s.sint(8), s.bytes(32)
    n = s.uint(9)
    out.add("%s: addr_var" % who)
    return s.sint(32), s.uint(n)


def currencies(s, out, who):
    s.grams()
    e = s.maybe_ref()
    if e is not None:
        out.add("%s: extra currencies" % who)


def state_init(s, out, who):
    """`StateInit`, read from the slice: what is unusual in it."""
    if s.uint(1):
        out.add("%s: fixed prefix length %d" % (who, s.uint(5)))
    if s.uint(1):
        out.add("%s: tick-tock %d%d" % (who, s.uint(1), s.uint(1)))
    for x in ("code", "data"):
        if s.maybe_ref() is None:
            out.add("%s: no %s" % (who, x))
    if s.maybe_ref() is not None:
        out.add("%s: libraries" % who)


def message(cell, out, who):
    """`Message Any` or `MessageRelaxed Any`."""
    s = cell.slice()
    if s.uint(1):
        kind = "external" if not s.uint(1) else "external out"
        skip_address(s, out, who + " source")
        skip_address(s, out, who + " destination")
        if kind == "external":
            s.grams()
        else:
            s.uint(96)
            out.add("%s: external" % who)
    else:
        kind = "internal"
        s.uint(1)
        s.uint(1)
        bounced = s.uint(1)
        skip_address(s, out, who + " source")
        skip_address(s, out, who + " destination")
        currencies(s, out, who)
        flags = s.uint(8 * s.uint(4))
        s.grams()
        s.uint(96)
        if flags:
            out.add("%s: extra flags or IHR fee %s" % (who, flags if flags < 4 else "large"))
    if s.uint(1):
        ref = s.uint(1)
        out.add("%s %s with StateInit" % (kind, who))
        state_init(s.next_ref().slice() if ref else s, out, who + " StateInit")
    b = s.next_ref().slice() if s.uint(1) else s
    if kind == "internal" and bounced:
        out.add("%s: bounced%s" % (who, ", new format" if b.left() >= 32 and b.uint(32) == 0xfffffffe else ""))


def actions(root, out, code, arg):
    """The action list: `failed` marks the action the phase stopped at."""
    items, c = [], root
    while c is not None and len(items) < 300:
        s = c.slice()
        if s.left() == 0 and not c.refs:
            break
        items.append(c)
        c = c.refs[0] if c.refs else None
    items.reverse()
    out.add("actions: %s" % (len(items) if len(items) < 4 else "4-254" if len(items) < 255 else ">= 255"))
    for i, c in enumerate(items):
        if c.special:
            out.add("action: a special cell")
            continue
        s = c.slice()
        failed = " -> %d" % code if code and i == arg else ""
        if s.left() < 32:
            out.add("action: short%s" % failed)
            continue
        tag = s.uint(32)
        name = {SEND: "send", SET_CODE: "set code", RESERVE: "reserve", LIBRARY_ACTION: "change library"}.get(tag, "unknown")
        if name in ("send", "reserve") and s.left() >= 8:
            name += " mode %d" % s.uint(8)
        elif name == "change library" and s.left() >= 8:
            m = s.uint(7)
            name += " mode %d%s" % (m, " by reference" if s.uint(1) else "")
        out.add("action: %s%s" % (name, failed))
        if tag == SEND and len(c.refs) == 2:
            try:
                message(c.refs[1], out, "sent message")
            except (ValueError, IndexError):
                out.add("sent message: malformed%s" % failed)


def account(acc, out):
    s = acc.slice()
    if not s.uint(1):
        return
    skip_address(s, out, "account")
    for _ in range(2):
        s.uint(8 * s.uint(3))
    if s.uint(3):
        s.uint(256)
        out.add("account: storage dictionary hash")
    s.uint(32)
    if s.uint(1):
        s.grams()
        out.add("account: due payment")
    s.uint(64)
    currencies(s, out, "account")
    if s.uint(1):
        state_init(s, out, "account state")
    elif s.uint(1):
        out.add("account: frozen")


def features(tx_cell, acc, in_msg, action_list, precompiled=()):
    """The sorted words of a transaction (cells: the chain's transaction, the account before it, the message, the list)."""
    out = set()
    d = describe(tx_cell)
    for f, a in ((account, (acc, out)), (message, (in_msg, out, "message") if in_msg is not None else None),
                 (actions, (action_list, out, d.get("action.code"), d.get("action.arg") or 0) if action_list is not None and "action.code" in d else None)):
        if a is not None:
            try:
                f(*a)
            except (ValueError, IndexError):
                out.add("%s: not read" % f.__name__)
    if d.get("compute.exit_code") == -14 and d["compute.success"]:
        out.add("out of gas after a commit")
    if d.get("storage.due"):
        out.add("storage: due payment left")
    if d.get("storage.status"):
        out.add("storage: %s" % {2: "frozen", 3: "deleted"}[d["storage.status"]])
    if d.get("compute.gas_used", 0) >= 1000000:
        out.add("gas used >= 1000000")
    if d.get("action.skipped"):
        out.add("actions skipped")
    if d.get("bounce"):
        out.add("bounce: %s%s" % (d["bounce"], " after the action phase, code %d" % d["action.code"] if d.get("action.code") else ""))
    if d["destroyed"]:
        out.add("account destroyed")
    return sorted(out)
