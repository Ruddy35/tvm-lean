"""What an answer of the first screen (standard_answers.py) rests on beside its theorem. Two halves.

`gather`: from the log of the first run of the engine (standard_large.py), what the tool met of the things no theorem of `Tx.Guarded` speaks of: the parts of the message the contract reads
(is all of it signed?), whether it looks if a message bounced, whether it asks a sender for the operation, who makes it pay for gas or destroy itself, the checks the tool could not read.
It goes into the result as `evidence`.

`Rests`: for an answer that is proved, what it needs besides: **a condition stands unless something was found that lifts it.** So whatever the tool did not see, or a way to follow the code that
gathers no evidence (path by path), makes an answer weaker, never stronger. `hard`: with this left the answer is `open`; else it is `if` ("proved, but only if ..."), with the
condition in the same line.

An order counts as its owner's by a signature or by the address it comes from, and

* a signature is as good as the part of the message it covers, as the answer on replay (the same message again), and as the key: if it signs for another account too, a message for that one may work here;
* an address is as good as who can make it write: a message of the contract's own that bounced comes from it, and so does whatever a token wallet, an exchange, a bot writes at the word of others;
* whom the contract then pays, and how much, it may read in data that others can change."""

from __future__ import annotations

import json

import standard_names
import standard_orders as O
from words import T

# the operations a message that came back begins with, in both forms the network writes (`Tx.Fresh`): a message with another operation is none
BOUNCED_OPS = (0xFFFFFFFF, 0xFFFFFFFE)
# whose name is an address that writes
WRITERS = ("sender", "senderIn", "account", "listed", "listedIn")
NOBODY = ("op", "bounced", "anybody", "anyExternal", "anyInternal", "clock")

norm = lambda x: json.loads(json.dumps(x))


# ---- the first half: from the log

def lines(log: str, tag: str) -> list[dict]:
    return [json.loads(l[len(tag) + 3:]) for l in log.splitlines() if l.startswith(f"[{tag}] {{")]


def ops_of(who: list) -> list[int]:
    return [w[1] for w in who if w[0] == "op"]


def is_stranger(r) -> bool:
    """Whether the place of the code may be come to by a message of somebody the data do not name, or who writes at the word of others."""
    told = any(n in O.PASSED_ON for n in ops_of(r.who))
    named = [w for w in r.who if w[0] in standard_names.SIGNERS or w[0] in WRITERS and not told]
    return not named and ("clock", None) not in r.who


def costs(r) -> bool:
    """Whether a message sent may cost more than the message that set it off brought, in fees: unless it carries what is left of that one (mode 64), out of which they are taken."""
    j = r.sent or {}
    mode = j.get("mode")
    return r.free is not None or mode is None or not mode & 64 or bool(mode & (128 | 1)) or j.get("amount") != 0


def destroys(r) -> bool:
    """Whether a message sent may take the account with it (mode +32: destroyed if nothing is left)."""
    mode = (r.sent or {}).get("mode")
    return r.free is not None or mode is None or bool(mode & 32)


def gather(log: str, rs: list, beside: list, stopped: dict, op_words) -> dict:
    """`rs`: the places that do something (`standard_large.Record`), `beside`: those where gas is asked for (`gas`) or a signature is checked (`sign`)."""
    lost = sorted({*stopped, *(r.kind for r in [*rs, *beside] if r.free)})
    reads: dict = {}
    for j in lines(log, "read"):
        reads.setdefault(j["kind"], []).append(j["read"])
    unread: dict = {}
    for j in lines(log, "unread"):
        unread.setdefault(j["kind"], []).append(" ".join((j["fact"], j.get("of", "")[:120])))
    # the operations by which a signed message does something, of the kinds where every such place has one: with one alone it does not matter that it is not signed
    ops: dict = {}
    for r in rs:
        if r.signed or any(w[0] in standard_names.SIGNERS for w in r.who):
            ops.setdefault(r.kind, set()).add(tuple(ops_of(r.who)))
    asked = []
    for r in rs:
        if r.kind != "int" or any(w[0] in standard_names.SIGNERS for w in r.who):
            continue
        mine = [n for n in ops_of(r.who) if n not in BOUNCED_OPS]
        for w in r.who:
            if w[0] in WRITERS or w[0] in O.SIBLINGS:
                asked.append({"who": norm(list(w)), "what": r.what, "op": bool(mine), "n": r.n})
    by = lambda l: list(dict.fromkeys(op_words(n) for r in l for n in ops_of(r.who)))
    some = lambda l: {"ops": by(l), "other": any(not ops_of(r.who) for r in l)} if l else None
    sends = [r for r in rs if r.what == "send" and r.kind == "int" and is_stranger(r)]
    # (a run let go of was not followed: what it does is in all the lists, whatever it is)
    return {"lost": lost, "reads": reads, "oneop": sorted(k for k, l in ops.items() if len(l) == 1 and len(next(iter(l))) == 1), "unread": unread, "asked": asked,
            "tosender": any(r.what == "send" and r.kind == "int" and any(w[0] in standard_names.SIGNERS for w in r.who) and (r.sent or {}).get("to") in ("sender", None) for r in rs),
            "gas": some([r for r in beside if r.what == "gas" and is_stranger(r)]), "fees": some([r for r in sends if costs(r)]), "destroy": some([r for r in sends if destroys(r)])}


# ---- what is signed

def sig_of(w) -> tuple | None:
    """What the signature of the name covers: a `Tx.SigPlace` (`after`, `ref`, `last`) or `("bits", q)`."""
    x = w[1][-1]
    if w[0] == "signer":
        return tuple(x)
    of, y = x
    return ("bits", y) if of == "bits" else tuple(y)


def covers(sig: tuple, q: int, w: int) -> bool | None:
    """Whether the `w` bits at the bit `q` of the body itself are in what is signed; None: not known. With the signature at the end, all before it is: nobody can write anything in the signature itself."""
    if sig[0] == "last":
        return True
    if sig[0] == "after":
        return q >= sig[1] + 512
    if sig[0] == "bits":
        # (of the bits after the signature whole bytes are signed: up to seven at the end are not)
        return None if q >= sig[1] + 512 and (q + w - sig[1] - 512) % 8 else q >= sig[1] + 512
    return False


def unsigned(sig: tuple, r: dict) -> bool:
    """Whether the part `r` of the body (`BodyRead`, TvmLean/Proofs/Engine/Reads.lean) may lie outside of what is signed, the signature itself apart."""
    path, at, exact, n = r["path"], r["from"], r["exact"], r["n"]
    if sig[0] == "last":
        return False
    if sig[0] == "after":
        return not path and at < sig[1]
    itself = not path and at >= sig[1] and exact and n is not None and at + n <= sig[1] + 512
    if sig[0] == "bits":
        return bool(path) or at < sig[1]
    return path[:1] != [sig[2]] and not itself


def part_words(r: dict) -> str:
    where = T(f"reference {'.'.join(map(str, r['path']))} of the message", f"ссылка {'.'.join(map(str, r['path']))} сообщения") if r["path"] else ""
    if not r["path"] and r["exact"] and (r["from"], r["n"]) == (0, 32):
        return T("the operation (the first 32 bits)", "операция (первые 32 бита)")
    if r["n"] is None or not r["exact"]:
        return where or T(f"what follows the first {r['from']} bits", f"то, что идёт после первых {r['from']} бит") if r["from"] or where else T("the message itself", "само сообщение")
    bits = T(f"bits {r['from']} to {r['from'] + r['n'] - 1}", f"биты с {r['from']} по {r['from'] + r['n'] - 1}")
    return bits + (T(" of ", ", ") + where if where else "")


# ---- the second half: for the answers

# what an answer may need, in a few words (tools/corpus/run.py report)
KINDS = {"twice": "a signed message that may work twice", "unsigned": "a part of a signed message that is read and not signed, or may be", "bringer": "who brings a signed message", "elsewhere": "the key at another account",
         "written": "who can make a trusted address write", "back": "a message that came back taken for an order", "sibling": "what the code of a contract it trusts lets others ask", "configured": "whom the network's configuration names",
         "library": "a library cell on the way to a name", "list": "a list in the data that may be malformed", "data": "data that others may change", "rent": "the rent for what others write", "gas": "gas that others make it pay",
         "fees": "fees that others make it pay", "deleted": "an account that others may have deleted", "unread": "a check that was not read", "answers": "what its answers say", "counter": "a counter that is not known to be signed"}


class Condition:
    """`kind`: a word for it (`KINDS`); `short`: what must hold, to follow "proved, but only if"; `long`: why, in a sentence; `hard`: with this left nothing is said to be proved; `paths`: where to look."""

    def __init__(self, kind: str, short: str, long: str, hard: bool = False, paths: list = (), hint: str = ""):
        assert kind in KINDS, kind
        self.kind = kind
        self.short, self.long, self.hard, self.paths, self.hint = short, long, hard, list(paths), hint


class Rests:
    """`answers`: standard_answers.Answers."""

    WHAT = {"send": ("send",), "to": ("send",), "within": ("more",), "once": ("more",), "back": ("back",), "data": ("data",), "rest": ("data",), "field": ("data",), "code": ("code",)}

    def __init__(self, answers):
        self.a, self.r = answers, answers.r
        self.e = self.r.get("evidence")

    def pairs(self, names: list[str]) -> list[tuple]:
        """Whom the answer trusts with what, `(name, what)`: those of its rules, and those who can change what says who they are."""
        p = self.a.full
        out: list[tuple] = []
        for x in p.part["rules"]:
            if x["name"] in names and x["topic"] in self.WHAT:
                out += [(norm(w), what) for w in x["who"] if w[0] not in NOBODY for what in self.WHAT[x["topic"]]]
                # (`to`: the addresses of the data it sends to: who can change these)
                out += [(norm(w), "data") for s in x.get("places", []) for w in (p.rule_of(s) or {"who": []})["who"] if w[0] not in NOBODY]
        i = 0
        while i < len(out):
            w = out[i][0]
            i += 1
            if standard_names.configured(w):
                continue
            if w[0] == "self":
                # (its own messages say what those say who make it send)
                out += [y for y in ((norm(v), "send") for v in p.rules.get("send", {"who": []})["who"] if v[0] not in NOBODY) if y not in out]
                continue
            place = standard_names.own_place(w)
            rules = [p.rule_of(place)] if place is not None else []
            if place is None and w[0] != "self" or standard_names.in_dictionary(w):
                rules.append(p.rules["data"] if p.shown("data") else p.rules.get("rest"))
            for x in filter(None, rules):
                out += [y for y in ((norm(v), "data") for v in x["who"] if v[0] not in NOBODY) if y not in out]
        return list({json.dumps(x): x for x in out}.values())

    def of(self, topic: str, names: list[str]) -> list[Condition]:
        """What the answer rests on besides, if it is proved over all kinds of transaction."""
        if self.a.full is None:
            return []
        if topic == "gas":
            # (who pays for the gas is a theorem of its own, not one of these rules)
            signers = [norm(w) for x in self.r.get("gas", []) if x["name"] in names for w in x["who"] if w[0] in standard_names.SIGNERS]
            return self.signed(topic, signers) + self.names(signers)
        pairs = self.pairs(names)
        # (a contract that never does it needs nobody)
        out: list[Condition] = []
        who = list({json.dumps(w): w for w, _ in pairs}.values())
        signers = [w for w in who if w[0] in standard_names.SIGNERS]
        if topic != "replay":
            out += self.signed(topic, signers)
            for w in who:
                if w[0] in WRITERS or w[0] in O.SIBLINGS:
                    out += self.writes(w, {x for v, x in pairs if v == w})
        # (whoever the rule on signed messages inside others leaves out: if his name says nothing, that rule says nothing of any)
        inside = self.a.full.rules.get("inside") if topic == "replay" or signers else None
        out += self.names([*who, *(w for w in map(norm, (inside or {}).get("who", [])) if w not in who)])
        out += self.data(topic, who, names)
        if topic == "ton":
            out += self.fees()
        if topic == "owner":
            out += self.owners(names)
        return out

    # who signs

    def signed(self, topic: str, signers: list) -> list[Condition]:
        if not signers:
            return []
        out = [c for w in signers for c in self.covered(w)]
        verdict = self.a.replayed()
        if verdict != "proved":
            out.append(Condition("twice", T("no signed message can be used twice, which is **not proved** (the question below)", "ни одно подписанное сообщение нельзя использовать дважды, а это **не доказано** (вопрос ниже)"),
                                 T("Whoever has a signed message, and anybody can read those that were sent, could send it again: the same payment, the same order once more. Whether that is prevented is the question "
                                   "*Can a signed message be used twice?*, and that answer is not `proved`.",
                                   "Кто угодно может прочитать уже отправленное подписанное сообщение и прислать его снова: тот же платёж, тот же приказ ещё раз. Не даёт ли этого контракт — отдельный вопрос этой страницы, "
                                   "*Может ли подписанное сообщение сработать дважды?*, и ответ на него — не `доказано`.")))
        return out + [c for w in signers if (c := self.elsewhere(w))]

    def covered(self, w) -> list[Condition]:
        """Whether the signature covers all that the contract reads of the message."""
        sig, key = sig_of(w), self.key(w)
        kinds = [k for k in ("ext", "int") if self.e is None or k in self.e["reads"] or k in self.e["lost"]]
        if sig == ("last",) or sig == ("after", 0):
            bad = []
        elif self.e is None or any(k in self.e["lost"] for k in kinds):
            return [Condition("unsigned", T(f"the contract reads nothing of a signed message that the signature with {key} does not cover", f"контракт не читает в подписанном сообщении ничего, чего не покрывает подпись ключа из {key}"),
                              T("The signature covers only a part of the message. Whether the contract reads the rest, too, was not checked: whoever has a signed message could write something else there.",
                                "Подпись покрывает только часть сообщения. Читает ли контракт и остальное, не проверено: у кого есть подписанное сообщение, тот мог бы вписать туда другое."))]
        else:
            # (another operation is another way: there the signature is asked again, or somebody else is; if signed messages have one operation alone, a message with another is none of them)
            op = {"path": [], "from": 0, "exact": True, "n": 32}
            bad = [r for k in kinds for r in self.e["reads"].get(k, []) if unsigned(sig, r) and not (r == op and k in self.e.get("oneop", []))]
        if bad:
            parts = list(dict.fromkeys(part_words(r) for r in sorted(bad, key=lambda r: (r["path"], r["n"] is None, r["from"]))))
            return [Condition("unsigned", "", T(f"**The signature does not cover all that the contract reads.** Not signed: {', '.join(parts[:4])}{' …' if len(parts) > 4 else ''}. Whoever has a signed message can write something else "
                                    "there, and the signature stays good: another receiver, another amount, another operation, if that is what stands there.",
                                    f"**Подпись покрывает не всё, что читает контракт.** Не подписано: {', '.join(parts[:4])}{' …' if len(parts) > 4 else ''}. У кого есть подписанное сообщение, тот может вписать туда другое, "
                                    "и подпись останется верной: другого получателя, другую сумму, другую операцию, если там лежит это."), True,
                              hint=T("what does the contract do with the part of the message that is not signed?", "что контракт делает с неподписанной частью сообщения?"))]
        if self.e is not None and self.e.get("tosender") and any(k == "int" for k in kinds):
            return [Condition("bringer", T("it does not matter who brings a signed message: the contract may send to him", "неважно, кто принёс подписанное сообщение: контракт может отправить что-то ему"),
                              T("A signed message can be brought in a message of another contract, and what the contract then sends may go to whoever brought it. Who that is, is not signed.",
                                "Подписанное сообщение может принести другой контракт, и то, что этот тогда отправит, может уйти принёсшему. Кто он, не подписано."))]
        return []

    def key(self, w) -> str:
        place = standard_names.own_place(w)
        return self.a.field_of(self.r, place) if place is not None else T("its data", "его данных") if not standard_names.configured(w) else T("the network's configuration", "конфигурации сети")

    def elsewhere(self, w) -> Condition | None:
        """The same key at another account."""
        key, places = self.key(w), (self.r.get("evidence") or {}).get("account") or []
        if (self.r.get("evidence") or {}).get("me"):
            # (the address of this account is in what is signed, and is asked for)
            return None
        long = T("A message signed for another account of the same key may work here as well: a payment made from that one could then be repeated from this one, by anybody.",
                 "Сообщение, подписанное для другого счёта с тем же ключом, может сработать и здесь: платёж с того счёта смог бы повторить с этого кто угодно.")
        if places:
            f = ", ".join(self.a.field_of(self.r, s) for s in places)
            return Condition("elsewhere", T(f"the key in {key} signs for no other account with the same number in {f}", f"ключ из {key} не подписывает для другого счёта с тем же числом в {f}"),
                             long + T(f" The contract takes only messages with its number from {f}, so another number tells the accounts apart. Wallets of one key often have the same.",
                                      f" Контракт принимает только сообщения со своим числом из {f}, так что счета с разными числами не спутать. Но у кошельков одного ключа оно часто одинаковое."))
        return Condition("elsewhere", T(f"the key in {key} signs for no other account", f"ключ из {key} не подписывает ни для какого другого счёта"),
                         long + T(" The tool did not see the contract check that the message was signed for this account.", " Проверки, что сообщение подписано именно для этого счёта, инструмент не увидел."))

    # who writes

    def writes(self, w, what: set) -> list[Condition]:
        """An address is as good as who can make it write."""
        m = self.a.who_words(self.r, [w], True)
        address = self.address(w)
        mine = [x for x in (self.e or {}).get("asked", []) if x["who"] == w and x["what"] in what]
        out = []
        if self.e is None and (place := standard_names.own_place(w)) is not None:
            # path by path: the operation of each path is known, or not
            ways = [q for q in self.r["paths"] if q["kind"] == "internal" and any(norm(self.a.place(s)) == norm(place) for s in q.get("from", []))]
            if ways and all(self.a.op_of(q["id"]) not in (None, *BOUNCED_OPS) for q in ways):
                return []
        if self.e is None or not mine and not standard_names.configured(w):
            return [Condition("written", T(f"nobody else can make {address} write, nor a message sent to it come back", f"заставить {address} написать не может никто другой и отправленное туда сообщение не возвращается"),
                              T(f"The contract obeys {m}. Whether it looks at the operation, or whether a message only came back (bounced), was not checked.",
                                f"Контракта слушается такое: {m}. Смотрит ли он на операцию и не вернувшееся ли это сообщение, не проверено."))]
        # (that it did not come back is said in the rules themselves: `Tx.Who.fresh`)
        if any(what & set(self.WHAT[x["topic"]]) and w in norm(x["who"]) and w not in norm(x.get("fresh", [])) for x in self.a.full.part["rules"] if x["topic"] in self.WHAT and x["status"] == "shown"):
            paths = [p["id"] for p in self.r["paths"] if p.get("cameBack") == w and set(p["what"]) & what]
            out.append(Condition("back", "", T(f"**A message that came back counts as an order.** When a message of the contract to {address} fails there, the network sends it back, and it comes from that address, too: whoever is "
                                       "there has written nothing. The tool did not see the contract look at that.",
                                       f"**Вернувшееся сообщение сходит за приказ.** Если сообщение контракта, отправленное на {address}, там не принято, сеть возвращает его, и приходит оно с того же адреса, хотя оттуда никто "
                                       "ничего не писал. Что контракт это проверяет, инструмент не увидел."), True, paths,
                                 T("what does the contract do with a message that came back from there?", "что контракт делает с сообщением, которое вернулось оттуда?")))
        if any(not x["op"] for x in mine) and w[0] not in O.SIBLINGS:
            out.append(Condition("written", T(f"nobody else can make {address} write (a token wallet, say, writes whenever anybody sends tokens)",
                                   f"заставить {address} написать не может никто другой (кошелёк жетонов, например, пишет, когда кто угодно пришлёт жетоны)"),
                                 T("The contract does not ask that address for the operation: whatever comes from there is an order. If that is a contract, whoever can make it write gives the order. A token wallet writes "
                                   "whenever anybody sends the contract tokens.",
                                   "Операцию у этого адреса контракт не спрашивает: приказ — всё, что оттуда пришло. Если там контракт, приказывает тот, кто может заставить его написать. Кошелёк жетонов пишет каждый раз, "
                                   "когда кто угодно пришлёт контракту жетоны.")))
        if w[0] in O.SIBLINGS and not O.free_parts(*O.sibling(*w)[2:]):
            out.append(Condition("sibling", T("the contract it obeys by its code lets no stranger ask for this", "контракт, которого он слушается по его коду, не даёт постороннему этого потребовать"),
                                 T("It obeys another contract that is deployed with a code and data it knows. What that one lets others ask for is up to its code, and that code was not checked here.",
                                   "Он слушается другого контракта, развёрнутого с известными ему кодом и данными. Чего тот позволяет требовать другим, решает его код, а он здесь не проверен.")))
        return out

    def address(self, w) -> str:
        place = standard_names.own_place(w)
        if w[0] in O.SIBLINGS:
            return T("the contract it knows by its code", "контракт, известный ему по коду")
        if standard_names.in_dictionary(w):
            return T("an address of its list", "адрес из его списка")
        if place is not None:
            return T(f"the address in {self.a.field_of(self.r, place)}", f"адрес из {self.a.field_of(self.r, place)}")
        return T("the address in a reference of its data", "адрес из ссылки его данных") if not standard_names.configured(w) else T("the address the configuration names", "адрес, названный конфигурацией")

    def names(self, who: list) -> list[Condition]:
        """What the names assume."""
        out = []
        if any(standard_names.configured(w) for w in who):
            out.append(Condition("configured", T("the network's configuration names the right one there (the validators decide that by their votes)", "конфигурация сети называет там того, кого надо (это решают голосованием валидаторы)"), ""))
        inside = [w for w in who if w[0] in ("senderIn", "siblingIn") and (w[0] != "siblingIn" or w[1][0]) or w[0] in standard_names.IN_CELL and not standard_names.configured(w) and w[1][0][1]
                  or w[0] in O.SIBLINGS and any(q[0] in ("fieldIn", "data") and q[1] for q in O.init_parts(*O.sibling(*w)[2:]))]
        if inside:
            out.append(Condition("library", T("no library cell lies in its data on the way to that name", "в его данных на пути к этому имени нет библиотечной ячейки"),
                                 T("The name lies in a reference of the data. The theorem says who it is if the cells on the way are ordinary ones; of a library cell in the place of one it says nothing.",
                                   "Имя лежит в ссылке данных. Теорема говорит, кто это, если ячейки на пути к нему обычные; если вместо одной из них лежит библиотечная, она не говорит ничего.")))
        if any(w[0] in ("signerIn", "listedIn") and not standard_names.configured(w) for w in who):
            out.append(Condition("list", T("the list in its data is in order, as it is if the contract itself wrote it", "список в его данных не испорчен, как и должно быть, если его записал сам контракт"),
                                 T("Of a list (a dictionary) that is malformed the theorem says nothing.", "О списке (словаре), который устроен неправильно, теорема не говорит ничего.")))
        return out

    # what it reads in its own data

    def data(self, topic: str, who: list, names: list[str]) -> list[Condition]:
        """Whom it pays, and how much, it may read in data that a stranger has written; and whom it obeys."""
        # (the clock makes it do what its data say, too)
        acts = who or any(w[0] in ("clock", "self") for x in self.a.full.part["rules"] if x["name"] in names and x["topic"] in self.WHAT for w in x["who"])
        moved, _ = self.a.moved(self.a.full) if topic != "replay" else ([], [])
        if not moved:
            return []
        what = ", ".join(moved)
        out = []
        if topic == "owner":
            # (another owner, or what is worth as much, may be kept there: who is asked is only as far as the tool saw)
            out.append(Condition("data", T(f"the other data, which strangers may change ({what}), do not say who owns it, now or next, and are worth nothing (a balance, a price)",
                                           f"другие данные, которые могут менять посторонние ({what}), не говорят, кто владелец сейчас или следующий, и ничего не стоят (баланс, цена)"),
                                 T("The answer speaks of the addresses and keys that the tool saw the contract ask for. Another owner may be kept in the other data, or what a new owner is taken from.",
                                   "Ответ говорит об адресах и ключах, о которых, как увидел инструмент, контракт спрашивает. В остальных данных может лежать ещё один владелец или то, из чего берут следующего.")))
        elif acts:
            does = {"ton": T("whom it pays, and how much, does", "то, кому он платит и сколько,"), "orders": T("what it orders, and whom, does", "то, что он велит и кому,"),
                    "code": T("which code it installs does", "то, какой код он ставит,")}[topic]
            out.append(Condition("data", T(f"{does} not depend on the other data, which strangers may change ({what})", f"{does} не зависит от других данных, а их могут менять посторонние ({what})"),
                                 T("Who gives the order is checked. But where the money or the order then goes, and how much, the contract may read in its data, and the tool could not confirm that only those named can change "
                                   "these. A stranger could write himself in there and wait for the owner.",
                                   "Кто приказывает, проверено. Но куда тогда уйдут деньги или приказ и сколько, контракт может прочесть в своих данных, а что их меняют только названные, инструмент не подтвердил. "
                                   "Посторонний мог бы вписать туда себя и дождаться владельца.")))
        if topic == "ton":
            out.append(Condition("rent", T(f"the rent for what strangers write in its data ({what}) is not counted", f"плата за хранение того, что запишут в его данные посторонние ({what}), не в счёт"),
                                 T("**Storage.** The account pays rent for all it keeps, as long as it keeps it. Whoever can make its data grow makes it pay more.",
                                   "**Хранение.** За всё, что счёт хранит, он платит, пока хранит. Кто может увеличить его данные, тот заставляет его платить больше.")))
        return out

    def fees(self) -> list[Condition]:
        """What leaves the account besides the messages: gas, and the fees of what it sends."""
        if self.e is None or "int" in self.e["lost"]:
            return [Condition("fees", T("fees are not counted (gas, and the fees of what it sends): whether strangers can make it pay them was not checked", "комиссии не в счёт (газ и плата за отправку): могут ли их вызвать посторонние, не проверено"), "")]
        by = lambda x: (", ".join(f"`{o}`" for o in x["ops"][:3]) + (" …" if len(x["ops"]) > 3 else "")) if x["ops"] else T("any message", "любое сообщение")
        out = []
        if x := self.e["gas"]:
            out.append(Condition("gas", T(f"gas is not counted: a stranger can make it pay for gas out of its own TON ({by(x)}), as often as he likes", f"газ не в счёт: посторонний может заставить его платить за газ из своих тонкоинов ({by(x)}), сколько угодно раз"),
                                 T("**Gas.** The contract agrees to pay for the work itself (`ACCEPT` or `SETGASLIMIT`) before it knows that somebody named in its data has written: up to a whole TON for a message that brings next to nothing.",
                                   "**Газ.** Контракт соглашается платить за работу сам (`ACCEPT` или `SETGASLIMIT`), ещё не зная, что пишет кто-то из названных в его данных: до целого тонкоина за сообщение, в котором почти ничего нет.")))
        if x := self.e["fees"]:
            out.append(Condition("fees", T(f"fees are not counted: for what a stranger makes it send ({by(x)}) it may pay out of its own TON, as often as he likes", f"комиссии не в счёт: за то, что его заставит отправить посторонний ({by(x)}), он может платить из своих тонкоинов, сколько угодно раз"),
                                 T("**The fees of what it sends**, and the gas of the message that asked for it, may come out of its own TON: the message it sends does not carry just what is left of the one that came.",
                                   "**Плата за отправку** и газ сообщения, которое о ней попросило, могут идти из его собственных тонкоинов: отправленное сообщение несёт не просто остаток пришедшего.")))
        return out

    def owners(self, names: list[str]) -> list[Condition]:
        """That the addresses and keys the answer names are all, and that the account stays."""
        out = []
        never = self.a.full.shown("data") and not self.a.full.rules["data"]["who"]
        x = (self.e or {}).get("destroy")
        if (self.e is None or "int" in self.e["lost"] or x) and not never:
            by = T("by the operation ", "операцией ") + ", ".join(f"`{o}`" for o in x["ops"][:3]) if x and x["ops"] else ""
            out.append(Condition("deleted", T("nobody has the account deleted" + (f" (a stranger may be able to, {by})" if by else "") + ": deployed anew it has its first owner again",
                                   "никто не добьётся удаления счёта" + (f" (посторонний, возможно, может {by})" if by else "") + ": развёрнутый заново, он снова с первым владельцем"),
                                 T("A message can take the account with it (`destroy if nothing is left`, mode +32). Anybody can then deploy it anew, with the data of the first day: the owner of that day, his key, everything.",
                                   "Отправленное сообщение может уничтожить счёт (режим +32, «уничтожить, если ничего не осталось»). Тогда кто угодно может развернуть его заново с данными первого дня: с тем владельцем, с тем ключом.")))
        if never:
            return out
        unread = [f for k in (self.e or {}).get("unread", {}).values() for f in k]
        if self.e is None or self.e["lost"] or unread:
            out.append(Condition("unread", T("it obeys no other address or key than those named here: it makes a check, too, that the tool could not read" if unread else "it obeys no other address or key than those named here, which was not checked",
                                   "никаких других адресов и ключей, кроме названных здесь, он не слушается: он делает и проверку, которой инструмент не прочёл" if unread else "никаких других адресов и ключей, кроме названных здесь, он не слушается, а это не проверено"),
                                 T("The contract may ask for others in a way the tool does not follow, as for the hash of an address. Who can change those is not said here.",
                                   "Контракт может спрашивать и о других способом, который инструмент не прослеживает, например сверять хэш адреса. Кто может сменить их, здесь не сказано.")))
        return out
