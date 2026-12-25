"""The first screen of the page of `contract-check --standard` (standard_page.py), for a person who does not program: can a
stranger take the money, change the owner or the key, replace the code, use a signed message twice, burn the money on fees.

Each answer is one of three:

* `proved`: no, and the rules named say so, theorems of the module checked by the kernel, over every kind of transaction;
* `open`: not proved, with the paths of the code on which the tool does not see what would forbid it;
* `unseen`: not looked at, or not to the end: nothing follows, neither good nor bad.

A stranger is whoever the data does not name: a rule `only a message of X` answers nothing if a stranger can make himself X.
So an answer that rests on a key or an address of the data is `proved` only if what is written there is itself shown to
change by such messages only (`Part.safe`)."""

from __future__ import annotations

import json

import words as w
from words import T

# those who are nobody in particular: what they may do is open to everybody
OPEN = ("op", "bounced", "anybody", "anyExternal", "anyInternal")
TOPICS = ("money", "owner", "code", "replay", "gas")


def norm(x):
    return json.loads(json.dumps(x))


def title(topic: str) -> str:
    return {"money": T("Can a stranger take the money?", "Может ли посторонний забрать деньги?"),
            "owner": T("Can a stranger change the owner or the key?", "Может ли посторонний сменить владельца или ключ?"),
            "code": T("Can a stranger replace the code?", "Может ли посторонний подменить код?"),
            "replay": T("Can a signed message be used twice?", "Может ли подписанное сообщение сработать дважды?"),
            "gas": T("Can a stranger burn its money on fees?", "Может ли посторонний сжечь его деньги на комиссиях?")}[topic]


def label(verdict: str) -> str:
    return {"proved": T("No: proved", "Нет: доказано"),
            "open": T("Not proved: here is the path", "Не доказано: вот путь"),
            "unseen": T("Not looked at", "Не проверено")}[verdict]


class Part:
    """What one proof shows (`parts` of the result), as the answers need it."""

    def __init__(self, r: dict, part: dict):
        self.r, self.part = r, part
        self.rules = {x["topic"]: x for x in part["rules"] if x["topic"] != "field"} if part else {}
        self.fields = {x["field"]: x for x in part["rules"] if x["topic"] == "field"} if part else {}
        self.places = [norm(f["place"]) for f in r["fields"]]

    def shown(self, topic: str) -> bool:
        return self.part.get("proved", False) and self.rules.get(topic, {}).get("status") == "shown"

    def rule_of(self, place) -> dict | None:
        """The rule that says who changes the field at the place."""
        i = self.places.index(norm(place)) if norm(place) in self.places else None
        if self.fields.get(i, {}).get("status") == "shown":
            return self.fields[i]
        if self.shown("data"):
            return self.rules["data"]
        return self.fields.get(i)

    def unsafe(self, who: list, seen: tuple = ()) -> list:
        """The places the authority `who` rests on that are not shown to change by it alone: `[(place, rule or None)]`."""
        out = []
        for kind, x in who:
            if kind in OPEN:
                # everybody may, by this: said of what is asked itself; of a field it rests on, that others can change it (below)
                if not seen:
                    out.append((kind, x))
                continue
            if kind == "clock":
                continue
            if kind == "self":
                # its own messages say what those say who make it send
                send = self.rules.get("send")
                if send is None or send["status"] != "shown":
                    out.append((None, send))
                elif "self" not in seen:
                    out += self.unsafe(send["who"], tuple(x for x in seen if x != "self") + ("self",)) if seen else [
                        (k, x) for k, x in send["who"] if k in OPEN] + self.unsafe([w for w in send["who"] if w[0] != "self"], ("self",))
                continue
            if kind == "senderIn":
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown" or any(k in OPEN for k, _ in rest["who"]):
                    out.append((None, rest))
                elif "refs" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "refs"))
                continue
            if kind in ("sibling", "siblingIn"):
                # (whoever deploys one is it: the parts of its data that are free are his to choose)
                _, parts, refs = x[1] if kind == "siblingIn" else x
                if any(p[0] in ("addr", "any") for p in parts) or None in refs:
                    out.append(("sibling", None))
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown" or kind == "siblingIn" and any(k in OPEN for k, _ in rest["who"]):
                    out.append((None, rest))
                elif "sibling" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "sibling"))
                continue
            place = norm(x[0] if kind in ("signer", "listed") else x)
            if kind == "listed":
                # the list itself is a reference of the data
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown":
                    out.append((None, rest))
                elif "refs" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "refs"))
            if str(place) in seen:
                continue
            rule = self.rule_of(place)
            if rule is None or rule["status"] != "shown" or any(k in OPEN for k, _ in rule["who"]):
                out.append((place, rule))
            else:
                out += self.unsafe(rule["who"], (*seen, str(place)))
        return out


class Answers:
    def __init__(self, r: dict, field_of, who_words):
        self.r, self.field_of, self.who_words = r, field_of, who_words
        self.paths = {p["id"]: p for p in r["paths"]}
        full = next((p for p in r["parts"] if p["scope"] == "all" and p["proved"]), None)
        self.full = Part(r, full) if full else None
        self.halves = [p for p in r["parts"] if p["scope"] != "all" and p["proved"]]

    # each question: (verdict, sentences, paths, rules it rests on)

    def of(self, topic: str) -> dict:
        if topic == "gas":
            verdict, text, paths, names = self.gas()
        elif not self.full:
            verdict, text, paths, names = self.halved(topic)
        else:
            verdict, text, paths, names = getattr(self, topic)(self.full)
        return {"topic": topic, "verdict": verdict, "text": text, "paths": paths, "rules": names}

    def all(self) -> list[dict]:
        return [self.of(t) for t in TOPICS]

    def halved(self, topic: str):
        """Without a proof over all kinds of transaction: what is known of one kind, and that the rest was not looked at."""
        rules = {"money": ("send", "to"), "owner": ("data",), "code": ("code",), "replay": ("replay",)}[topic]
        text, names = [], []
        for half in self.halves:
            p = Part(self.r, half)
            what = {"ext": T("Of external messages only", "Только о внешних сообщениях"),
                    "int": T("Of internal messages only", "Только о внутренних сообщениях")}[half["scope"]]
            for t in rules:
                if p.shown(t):
                    names.append(p.rules[t]["name"])
                    who = p.rules[t]["who"]
                    text.append(what + T(" it is proved: ", " доказано: ") + {
                        "send": T("the contract sends only when told by ", "контракт отправляет что-либо, только если это ") + self.who_words(self.r, who)
                        if who else T("the contract sends nothing", "контракт ничего не отправляет"),
                        "to": T("what it sends goes to addresses of its data", "то, что он отправляет, идёт на адреса из его данных"),
                        "data": T("the data changes only by ", "данные меняет только ") + self.who_words(self.r, who)
                        if who else T("they do not change the data", "данных они не меняют"),
                        "code": T("the code changes only by ", "код меняет только ") + self.who_words(self.r, who)
                        if who else T("they do not change the code", "кода они не меняют"),
                        "replay": T("each needs the counter of the data, which then grows", "каждому нужен счётчик из данных, и он после этого растёт")}[t] + ".")
            if topic == "code" and half["codeFixed"]:
                text.append(what + T(" it is proved: they do not change the code.", " доказано: кода они не меняют."))
        text.append(T("The tool did not follow every path of the code, so of the contract as a whole it says nothing here.",
                      "Инструмент прошёл не все пути кода, поэтому о контракте целиком здесь ничего не сказано."))
        return "unseen", text, [], names

    def weak(self, part: Part, who: list, what: tuple = ("data", "send", "code", "more")) -> tuple[list[str], list[str]]:
        """Why the authority `who` is not enough: the sentences and the paths."""
        text, paths = [], []
        for place, rule in part.unsafe(who):
            if place in OPEN:
                paths += [q["id"] for q in self.r["paths"] if (q.get("op") == rule if place == "op" else "op" not in q) and set(q.get("what", [])) & set(what)]
                text.append(T("But for the operations below the tool saw nobody asked for whom the data name: take them as open to everybody until their code is read.",
                              "Но для операций ниже инструмент не увидел проверки, что пишет кто-то из названных в данных: считайте их открытыми для всех, пока не прочитан их код.") if place != "bounced" else
                            T("But also a message of its own that came back does it: what is in one was not looked at.",
                              "Но это же делает и вернувшееся сообщение самого контракта: что в нём, не проверено."))
                continue
            if place == "sibling":
                text.append(T("But anyone can deploy such a contract, with an address of his own in it: what it then asks for is up to its code, which was not looked at here.",
                              "Но развернуть такой контракт, со своим адресом в нём, может кто угодно: о чём он потом попросит, зависит от его кода, а здесь тот не проверялся."))
                continue
            f = self.field_of(self.r, place) if place is not None else T("the references of the data", "ссылки данных")
            text.append(T(f"But it is not shown who can change {f}: whoever can, can become the one who is asked.",
                          f"Но кто может изменить {f}, не показано: кто может, тот может сам стать тем, кого спрашивают."))
            paths += rule["paths"] if rule else []
        return list(dict.fromkeys(text)), list(dict.fromkeys(paths))

    def who_only(self, part: Part, who: list, good: str, names: list[str], what: tuple = ("send",)):
        text, paths = self.weak(part, who, what)
        return ("open" if text else "proved"), [good, *text], paths, names

    def money(self, p: Part):
        rules = p.rules
        send = rules.get("send")
        large = self.r["probe"].get("large") and p.shown("within") and p.shown("once")
        if p.shown("send") and not (large and send["who"]):
            if not send["who"]:
                return "proved", [T("The contract never sends anything, to anybody.", "Контракт никому ничего не отправляет.")], [], [send["name"]]
            m = self.who_words(self.r, send["who"])
            return self.who_only(p, send["who"], T(f"Only {m} makes the contract send money.", f"Отправить деньги контракт заставляет только {m}."), [send["name"]])
        if p.shown("to"):
            to = rules["to"]
            who = [("sender", s) for s in to["places"]]
            f = ", ".join(self.field_of(self.r, s) for s in to["places"])
            return self.who_only(p, who, T(f"Anyone may set off a payment, but all of it goes to the address in {f}.",
                                          f"Вызвать отправку может любой, но всё идёт на адрес из {f}."), [to["name"]])
        if all(p.shown(t) for t in ("back", "within", "once")):
            who = [x for t in ("back", "within", "once") for x in rules[t]["who"]]
            m = T(" (but for ", " (кроме такого: ") + self.who_words(self.r, who) + ")" if who else ""
            return self.who_only(p, who, T(f"Whoever writes to it{m} gets at most one message back, with no more money than they sent themselves.",
                                          f"Кто ему пишет{m}, получает в ответ не больше одного сообщения и не больше денег, чем прислал сам."),
                                 [rules[t]["name"] for t in ("back", "within", "once")])
        if large:
            who = rules["within"]["who"]
            m = T(" (but for ", " (кроме такого: ") + self.who_words(self.r, who) + ")" if who else ""
            return self.who_only(p, who, T(f"Whoever writes to it{m} makes it send one message at most, with no more money than came with theirs.",
                                          f"Кто ему пишет{m}, может вызвать не больше одного сообщения и не больше денег, чем прислал сам."),
                                 [rules[t]["name"] for t in ("within", "once")], ("more",))
        bad = [q for t in ("back", "within", "once") if t in rules for q in rules[t]["paths"]] or (send["paths"] if send else [])
        text = [T("On these paths the contract sends a message, and the tool does not see that only someone named in its data can ask for it, "
                  "nor that it only returns what came.",
                  "На этих путях контракт отправляет сообщение, и инструмент не видит, что попросить об этом может только тот, кто назван в "
                  "данных, или что он лишь возвращает пришедшее.")]
        if all(p.shown(t) for t in ("back", "within")):
            text = [T("Each message goes back to whoever wrote, with no more than they sent, but there may be more than one: the sum is not proved.",
                      "Каждое сообщение идёт обратно написавшему и несёт не больше, чем он прислал, но их может быть несколько: сумма не доказана.")]
        return "open", text, list(dict.fromkeys(bad)), []

    def owner(self, p: Part):
        """The keys and addresses the contract asks for, and every address it keeps."""
        if p.shown("data") and not p.rules["data"]["who"]:
            return "proved", [T("The data of the contract never changes.", "Данные контракта никогда не меняются.")], [], [p.rules["data"]["name"]]
        asked = []
        for q in self.r["paths"]:
            asked += [norm(x) for x in q.get("from", [])] + [norm(s["key"]) for s in q.get("sigs", [])]
        asked = [[x["after"], x["part"]] if isinstance(x, dict) else x for x in asked]
        for x in p.part["rules"]:
            for kind, y in x["who"]:
                if kind in ("signer", "listed", "sender"):
                    asked.append(norm(y[0] if kind in ("signer", "listed") else y))
        asked = [x for i, x in enumerate(asked) if x in p.places and x not in asked[:i]]
        named = [f for f in p.places if f in asked]
        others = [norm(f["place"]) for f in self.r["fields"] if f["kind"] == "addr" and norm(f["place"]) not in asked]
        # the addresses in the references of the data: as good as the references
        inside = [w for x in p.part["rules"] for w in x["who"] if w[0] == "senderIn"]
        if inside and not named and not others:
            t, q = self.weak(p, inside[:1], ("data",))
            text = T("The addresses the contract asks for are in the references of its data.", "Адреса, о которых контракт спрашивает, лежат в ссылках его данных.")
            return ("open" if t else "proved"), [text, *t], q, [p.rules["data"]["name"]] if "data" in p.rules else []
        if not named and not others:
            return ("unseen", [T("The tool found no key and no address in the data that the contract asks for.",
                                 "Инструмент не нашёл в данных ни ключа, ни адреса, о которых контракт спрашивает.")], [], [])
        good, bad, paths, names = [], [], [], []
        for s in named + others:
            rule, f = p.rule_of(s), self.field_of(self.r, s)
            if rule is None or rule["status"] != "shown":
                bad.append(T(f"The tool does not see who may change {f}", f"Инструмент не видит, кто может изменить {f}") + (
                    "." if s in asked else T(" (an address the contract keeps).", " (адрес, который контракт хранит).")))
                paths += rule["paths"] if rule else []
                continue
            names.append(rule["name"])
            if not rule["who"]:
                good.append(T(f"{f} never changes.", f"{f} никогда не меняется."))
                continue
            good.append(T(f"{f} changes only by {self.who_words(self.r, rule['who'])}.", f"{f} меняет только {self.who_words(self.r, rule['who'])}."))
            t, q = self.weak(p, rule["who"], ("data",))
            bad += t
            paths += q
        return "open" if bad else "proved", [*bad, *good], list(dict.fromkeys(paths)), list(dict.fromkeys(names))

    def code(self, p: Part):
        if p.part["codeFixed"]:
            return "proved", [T("The code never changes, by anyone.", "Код не меняет никто и никогда.")], [], ["reachable"]
        rule = p.rules.get("code")
        if rule and rule["status"] == "shown":
            m = self.who_words(self.r, rule["who"])
            if not rule["who"]:
                return "proved", [T("The code never changes.", "Код никогда не меняется.")], [], [rule["name"]]
            v, text, paths, names = self.who_only(p, rule["who"], T(f"Only {m} replaces the code.", f"Код меняет только {m}."), [rule["name"]], ("code",))
            return v, [*text, T("What a new code would do nobody knows: all these answers are about the time before.",
                                "Что будет делать новый код, неизвестно: все эти ответы — о времени до его смены.")], paths, names
        return "open", [T("On these paths the code is replaced, and the tool does not see that only someone named in the data can ask for it.",
                          "На этих путях код меняется, и инструмент не видит, что попросить об этом может только тот, кто назван в данных.")], (
            rule["paths"] if rule else []), []

    def gas(self):
        """Who makes the account pay for the gas of an external message: of the runs that fail too (`RunsPay`), so not of a part."""
        rules = {x["topic"]: x for x in self.r.get("gas", [])}
        signed, counted = rules.get("pays"), rules.get("payscounted")
        if not signed:
            return "unseen", [T("Who makes the contract pay for an external message was not looked at.",
                                "Кто заставляет контракт платить за внешнее сообщение, не проверено.")], [], []
        if signed["status"] != "shown":
            return ("open", [T("The contract accepts an external message, and from then on pays for it, before the tool sees that it is signed with "
                               "a key of the data: then anyone can make it pay, with messages that fail, until nothing is left.",
                               "Контракт принимает внешнее сообщение и с этого момента платит за него раньше, чем инструмент видит, что оно подписано "
                               "ключом из данных: тогда заставить его платить сообщениями, которые падают, может кто угодно, пока не кончатся деньги.")],
                    signed["paths"], [])
        names = [signed["name"]]
        if signed.get("none") or not signed["who"]:
            return "proved", [T("The contract never pays for an external message; an internal one brings the money for its fees itself.",
                                "За внешние сообщения контракт не платит никогда, а внутреннее приносит деньги на комиссию само.")], [], names
        m = self.who_words(self.r, signed["who"]).replace("a message signed", "signed").replace("сообщение с подписью", "с подписью")
        text = [T(f"The contract pays for an external message only if it is {m}, also when the message then fails.",
                  f"Контракт платит за внешнее сообщение, только если оно {m}, — и тогда, когда сообщение потом падает.")]
        if counted and counted["status"] == "shown":
            names.append(counted["name"])
            text.append(T(f"And only if it carries the counter {self.field_of(self.r, counted['place'])}.",
                          f"И только если оно несёт счётчик {self.field_of(self.r, counted['place'])}."))
        if not self.full:
            return "unseen", [*text, T("That is proved. But the tool did not follow every path of the code, so who can change the key is not known.",
                                       "Это доказано. Но инструмент прошёл не все пути кода, поэтому кто может сменить ключ, неизвестно.")], [], names
        weak, paths = self.weak(self.full, signed["who"])
        if weak:
            return "open", [*text, *weak], paths, names
        # what a run does after it has paid is no theorem, only what the tool met
        codes = self.r.get("failsPaid", [])
        sends = [p["id"] for p in self.r["paths"] if p["kind"] == "external" and not p["quiet"]]
        if not codes and not sends:
            return "proved", text, [], names
        how = ([T("fails with the code ", "падает с кодом ") + ", ".join(codes)] if codes else []) + (
            [T("cannot send a message it was told to, as when the money is short", "не может отправить сообщение, которое ему велено, — например, не хватает денег")]
            if sends else [])
        return ("open", [*text, T("That is proved. One way is left: if the contract accepts a signed message and then " + T(" or ", " или ").join(how) +
                                  ", nothing is saved, its counter neither, and anyone can send the same message again, each time at the contract's expense, "
                                  "until it expires. The signer can avoid it by not signing such messages; the code does not.",
                                  "Это доказано. Остаётся один путь: если контракт принял подписанное сообщение, а потом " + T(" or ", " или ").join(how) +
                                  ", ничего не сохраняется, и счётчик тоже, и то же сообщение может прислать снова кто угодно, каждый раз за счёт контракта, "
                                  "пока оно не истечёт. Избежать этого может тот, кто подписывает: код этого не делает.")], sends, names)

    def replay(self, p: Part):
        inside = [q["id"] for q in self.r["paths"] if q["kind"] == "internal" and q.get("signature")]
        ext, rule = p.rules.get("external"), p.rules.get("replay")
        if ext and ext.get("idle"):
            verdict, paths, names = "proved", [], [ext["name"]]
            text = [T("An external message changes nothing and makes the contract send nothing: there is nothing to use twice.",
                      "Внешнее сообщение ничего не меняет и ничего не заставляет отправить: повторять нечего.")]
        elif ext and ext.get("none"):
            verdict, text, paths, names = "proved", [T("The contract accepts no external message: there is none to use twice.",
                                                       "Контракт не принимает внешних сообщений: повторять нечего.")], [], [ext["name"]]
        elif ext and self.r["probe"].get("large"):
            return ("unseen", [T("The contract takes signed external messages. Whether one can be used twice was not looked at: in a code of this size the tool does "
                                 "not look for the counter.",
                                 "Контракт принимает подписанные внешние сообщения. Может ли одно сработать дважды, не проверено: в коде такого размера "
                                 "инструмент счётчик не ищет.")], [], [])
        elif rule and rule["status"] == "shown":
            verdict, paths, names = "proved", [], [rule["name"], "no_replay"]
            text = [T(f"Each carries the counter in {self.field_of(self.r, rule['place'])}, which then grows and never becomes smaller.",
                      f"Каждое несёт счётчик из {self.field_of(self.r, rule['place'])}, а тот после этого растёт и никогда не уменьшается.")]
        else:
            return ("open", [T("On these paths an external message takes effect, and the tool finds no counter in the data that it must carry and that then grows. "
                               "The contract may guard it another way (a list of messages seen, a time limit): the tool does not know these.",
                               "На этих путях внешнее сообщение срабатывает, а счётчика в данных, который оно обязано нести и который после этого растёт, "
                               "инструмент не нашёл. Контракт может защищаться иначе (список виденных сообщений, срок): таких способов инструмент не знает.")],
                    rule["paths"] if rule else [], [])
        within = p.rules.get("inside")
        if inside and within and within["status"] == "shown":
            weak, more = self.weak(p, within["who"])
            text.append(T("The same holds of a signed message that comes inside an internal one.", "То же верно для подписанного сообщения внутри внутреннего."))
            return ("open" if weak else verdict), [*text, *weak], more, [*names, within["name"], "no_replay_inside"]
        if inside:
            return ("unseen", [T("Of external messages it is proved. ", "О внешних сообщениях доказано. ") + text[0],
                               T(f"But the contract also reads signatures in internal messages ({', '.join(inside[:6])}): whether one of these can be used twice was not looked at.",
                                 f"Но подписи контракт читает и во внутренних сообщениях ({', '.join(inside[:6])}): может ли такое сработать дважды, не проверено.")],
                    [], names)
        return verdict, text, paths, names


def limits() -> list[str]:
    """What none of the four answers covers, for the first screen."""
    return [
        T("**Who holds the key.** If it was stolen, or its owner signs something harmful, all of this stays true and the money is gone.",
          "**У кого ключ.** Если его украли или владелец подписал вредное, всё сказанное остаётся верным, а денег нет."),
        T("**Fees of internal messages.** They bring the money for their gas; whether the contract pays more for one, and the fees of what it sends, were not looked at.",
          "**Комиссии внутренних сообщений.** Деньги на газ они приносят сами; платит ли контракт за них сверх того и сколько стоит то, что он отправляет, не проверено."),
        T("**Tokens.** `Money` here is the TON the contract itself sends. The tokens it counts in its data are fields of the data like any other.",
          "**Токены.** «Деньги» здесь — TON, которые отправляет сам контракт. Токены, которые он считает в своих данных, — обычные поля данных."),
        T("**Money that is stuck.** That the owner can always get it out is not stated.",
          "**Застрявшие деньги.** Что владелец всегда сможет их забрать, не утверждается."),
        T("**Other contracts** it talks to, and whether prices and sums are right.",
          "**Другие контракты**, с которыми он общается, и верно ли он считает цены и суммы."),
        T("**The start.** The answers are about a contract of this code from the moment its data has the form below, until it is deleted; the "
          "code of the account must be this one.",
          "**Начало.** Ответы — о контракте с этим кодом, начиная с данных того вида, что ниже, и до его удаления; код счёта должен быть именно этот."),
    ]
