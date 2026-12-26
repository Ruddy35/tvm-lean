"""The result of `contract-check --standard` (standard.py) for people: a page in English or in Russian, and a few lines for the
terminal. A reading of the theorems, no proof: next to every sentence is the name of its rule in the module."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "contract-map"))
import report as rep  # noqa: E402
import standard_answers  # noqa: E402
import standard_names  # noqa: E402
import standard_orders  # noqa: E402
import words as w  # noqa: E402
from words import T  # noqa: E402


def field_of(r: dict, s) -> str:
    s = json.loads(json.dumps(s))
    for i, f in enumerate(json.loads(json.dumps(r["fields"]))):
        if f["place"] == s:
            return f"`field{i}`"
    return T("a field of the data", "поле данных")


def kind_words(kind: str, part) -> str:
    if part == "coins":
        return T("an amount", "сумма")
    if part in ("optAddr", "msgAddr"):
        return T("an address or none", "адрес или пусто")
    if kind == "addr":
        return T("an address", "адрес")
    if kind in ("keys", "list"):
        return T("a list of keys (a dictionary)", "список ключей (словарь)") if kind == "keys" else T("a list of addresses (a dictionary)", "список адресов (словарь)")
    if kind == "bits":
        return T(f"{part} bits", f"{part} бит")
    return T(f"a number, {part} bits", f"число, {part} бит")


def op_words(n: int) -> str:
    known = w.OPS.get(n)
    return f"0x{n:08x}" + (f" ({known[0]}, {known[1]})" if known else "")


def sibling_words(r: dict, kind: str, x: list, short: bool = False) -> str:
    """A contract named by the code it is deployed with (`standard_orders.SIBLINGS`), and by what its data is made of (not if `short`)."""
    _, _, parts, refs = standard_orders.sibling(kind, x)
    code = standard_orders.code_words(kind, x)
    if short:
        return T(f"a message from a contract with {code[0]}", f"сообщение от контракта с {code[1]}")
    said = []
    for p in standard_orders.init_parts(parts, refs):
        if p[0] == "lit" and p[1]:
            said.append(T("zeros", "нули") if not p[1].strip("0") else T(f"the bits {p[1]}", f"биты {p[1]}") if len(p[1]) <= 12 else
                        T(f"{len(p[1])} bits written in the code", f"{len(p[1])} бит, записанных в коде"))
        elif p[0] == "me":
            said.append(T("the address of this contract", "адрес этого контракта"))
        elif p[0] == "field":
            said.append(field_of(r, p[1]))
        elif p[0] == "addr":
            said.append(T("any address", "любой адрес"))
        elif p[0] == "any":
            said.append(T(f"any {p[1]} bits", f"любые {p[1]} бит"))
        elif p[0] == "fieldIn":
            said.append(T(f"what is written in reference {'.'.join(map(str, p[1]))} of the data", f"то, что записано в ссылке {'.'.join(map(str, p[1]))} данных"))
        elif p[0] == "ref":
            said.append(T("any reference", "любая ссылка"))
        elif p[0] == "data":
            j = ".".join(map(str, [*p[1], p[2]]))
            said.append(T(f"reference {j} of the data", f"ссылка {j} данных"))
        elif p[0] == "free":
            said.append(T("something the tool could not name", "что-то, чего инструмент не разобрал"))
    return T(f"a message from a contract with {code[0]}, deployed with the data ({', '.join(said)})", f"сообщение от контракта с {code[1]}, развёрнутого с данными ({', '.join(said)})")


def who_words(r: dict, who: list, short: bool = False) -> str:
    """By whom: messages, of whom. `short`: of a contract named by what it is deployed with only the code, of an address in a reference only which."""
    out = []
    for k, x in who:
        if k == "signer":
            out.append(T(f"a message signed with the key in {field_of(r, x[0])}", f"сообщение с подписью ключа из {field_of(r, x[0])}"))
        elif k == "listed":
            out.append(T(f"a message from an address of the list in {field_of(r, x[0])}", f"сообщение от адреса из списка в {field_of(r, x[0])}"))
        elif k in standard_names.IN_CELL:
            out.append(standard_names.words((k, x), lambda s: field_of(r, s)))
        elif k == "senderIn":
            at = ".".join(map(str, x[0]))
            bits = ", ".join(str(b) if isinstance(b, int) else {"coins": T("an amount", "сумма"), "msgAddr": T("an address", "адрес"), "optAddr": T("an address", "адрес")}[b]
                             for b in x[1][0]) or "0"
            out.append(T(f"a message from an address in reference {at} of the data", f"сообщение от адреса из ссылки {at} данных") + ("" if short else T(f" (after: {bits})", f" (после: {bits})")))
        elif k == "op":
            out.append(T(f"a message with the operation `{op_words(x)}` (whoever sends it)", f"сообщение с операцией `{op_words(x)}` (кто бы его ни прислал)"))
        elif k == "bounced":
            out.append(T("a message of its own that came back", "вернувшееся сообщение самого контракта"))
        elif k == "clock":
            out.append(T("the clock (a tick-tock transaction)", "часы (транзакция tick-tock)"))
        elif k == "anyExternal":
            out.append(T("any external message", "любое внешнее сообщение"))
        elif k == "anyInternal":
            out.append(T("any internal message", "любое внутреннее сообщение"))
        elif k == "self":
            out.append(T("a message from the contract itself", "сообщение от самого контракта"))
        elif k == "anybody":
            out.append(T("anybody", "кто угодно"))
        elif k == "sender":
            out.append(T(f"a message from the address in {field_of(r, x)}", f"сообщение от адреса из {field_of(r, x)}"))
        else:
            out.append(sibling_words(r, k, x, short))
    return T(" or ", " или ").join(dict.fromkeys(out))


def sentence(r: dict, x: dict, scope: str = "all") -> str:
    """What the rule `x` says, whether it is shown or not; `scope`: of the messages of one kind only."""
    who, topic = x["who"], x["topic"]
    m = who_words(r, who)
    if topic == "external" and x.get("idle"):
        return T("An external message changes nothing, sends nothing and installs no code.", "Внешнее сообщение ничего не меняет, ничего не отправляет и кода не ставит.")
    if topic == "external":
        # (a message from an account is an internal one)
        m = who_words(r, [x for x in who if x[0] in standard_names.SIGNERS] or who)
        m = m.replace("a message signed", "signed") if w.LANG == "en" else m
        return (T(f"An external message takes effect only if it is {m}.", f"Внешнее сообщение срабатывает, только если это {m}.")
                if who else T("No external message takes effect.", "Ни одно внешнее сообщение не срабатывает.") if x["status"] != "NOT shown" or x.get("none")
                else T("An external message takes effect only if it is signed with a key of the data.",
                       "Внешнее сообщение срабатывает, только если подписано ключом из данных."))
    if topic == "replay" and scope != "all":
        f = field_of(r, x["place"]) if "place" in x else T("of the data", "из данных")
        return T(f"It takes effect only if it carries the counter {f}, which then grows.",
                 f"Оно срабатывает, только если несёт счётчик {f}, и тот после этого растёт.")
    if topic == "replay":
        f = field_of(r, x["place"]) if "place" in x else ""
        return T("An external message that took effect once never does again" + (f": it carries the counter {f}, which then grows and never becomes smaller." if f else "."),
                 "Сработавшее внешнее сообщение не сработает второй раз" + (f": оно несёт счётчик {f}, а тот после этого растёт и никогда не уменьшается." if f else "."))
    if topic == "inside":
        f = field_of(r, x["place"]) if "place" in x else ""
        but = T(f" (but for {m})", f" (кроме такого: {m})") if who else ""
        return T(f"An internal message{but} does something only if it carries the counter {f}, which then grows: a signed message sent inside an internal one takes effect once too.",
                 f"Внутреннее сообщение{but} что-то делает, только если несёт счётчик {f}, а тот после этого растёт: подписанное сообщение внутри внутреннего тоже срабатывает один раз.") if f else T(
                 "That a signed message sent inside an internal one takes effect once.", "Что подписанное сообщение внутри внутреннего срабатывает один раз.")
    if topic == "data":
        return (T(f"The data changes only by {m}.", f"Данные меняет только {m}.") if who else
                T("The data never changes.", "Данные никогда не меняются.") if x["status"] != "NOT shown" else
                T("That only someone the data names (a key, an address) can change the data.", "Что данные меняет только тот, кто назван в данных (ключ, адрес)."))
    if topic == "field":
        f = f"`field{x['field']}`"
        return (T(f"{f} changes only by {m}.", f"{f} меняет только {m}.") if who else
                T(f"{f} never changes.", f"{f} никогда не меняется.") if x["status"] != "NOT shown" else
                T(f"That only someone the data names (a key, an address) can change {f}.", f"Что {f} меняет только тот, кто назван в данных (ключ, адрес)."))
    if topic == "rest":
        return (T(f"The rest of the data changes only by {m}.", f"Остальные данные меняет только {m}.") if who else
                T("The rest of the data never changes.", "Остальные данные никогда не меняются.") if x["status"] != "NOT shown" else
                T("That only someone the data names (a key, an address) can change the rest of the data.", "Что остальные данные меняет только тот, кто назван в данных (ключ, адрес)."))
    if topic == "send":
        return (T(f"Only {m} makes the contract send anything.", f"Отправить что-либо контракт заставляет только {m}.") if who else
                T("The contract sends nothing.", "Контракт ничего не отправляет.") if x["status"] != "NOT shown" else
                T("That only someone the data names (a key, an address) can make the contract send messages.", "Что отправлять сообщения контракт заставляет только тот, кто назван в данных (ключ, адрес)."))
    if topic == "back":
        return (T(f"But for {m}, the contract sends only back to the sender.", f"На любое сообщение, кроме такого: {m}, — контракт отправляет что-либо только обратно отправителю.") if who else
                T("The contract sends only back to the sender.", "Контракт отправляет только обратно отправителю."))
    if topic == "within":
        return (T(f"But for {m}, no message it sends carries more TON than the message it answers brought.",
                  f"На любое сообщение, кроме такого: {m}, — ни одно отправленное не несёт больше тонкоинов, чем принесло входящее.") if who else
                T("No message it sends carries more TON than the message it answers brought.",
                  "Ни одно отправленное сообщение не несёт больше тонкоинов, чем принесло входящее."))
    if topic == "once":
        return (T(f"But for {m}, the contract sends one message at most.", f"На любое сообщение, кроме такого: {m}, — контракт отправляет не больше одного сообщения.") if who else
                T("The contract sends one message at most for each it gets.", "На каждое сообщение контракт отправляет не больше одного."))
    if topic == "to":
        to = ", ".join(field_of(r, s) for s in x["places"])
        return T(f"Whatever the contract sends goes to the address in {to}.", f"Всё, что контракт отправляет, идёт на адрес из {to}.")
    if topic == "code":
        return (T(f"The code changes only by {m}.", f"Код меняет только {m}.") if who else
                T("That only someone the data names (a key, an address) can change the code.", "Что код меняет только тот, кто назван в данных (ключ, адрес)."))
    return x["name"]


def gas_rows(r: dict) -> list[tuple[str, str, str, list]]:
    """The statements on who pays for the gas (`result["gas"]`), as `rows`."""
    out = []
    for x in r.get("gas", []):
        if x["topic"] == "pays":
            m = who_words(r, x["who"]).replace("a message signed", "signed").replace("сообщение с подписью", "с подписью")
            t = (T(f"The account pays for the gas of an external message only if it is {m}, whether the message then takes effect or fails.",
                   f"Счёт платит за газ внешнего сообщения, только если оно {m}, — сработает оно потом или упадёт.") if x["who"] else
                 T("The account never pays for the gas of an external message.", "За газ внешнего сообщения счёт не платит никогда.") if x["status"] == "shown" or x.get("none") else
                 T("That the account pays for the gas of an external message only if it is signed with a key of the data.",
                   "Что счёт платит за газ внешнего сообщения, только если оно подписано ключом из данных."))
        else:
            t = T(f"The account pays for the gas of an external message only if it carries the counter {field_of(r, x['place'])}.",
                  f"Счёт платит за газ внешнего сообщения, только если оно несёт счётчик {field_of(r, x['place'])}.")
        out.append((x["status"], t, x["name"] + ".pays_ext", x["paths"]))
    return out


def rows(r: dict, part: dict) -> list[tuple[str, str, str, list]]:
    """The statements of one part (a proof over all kinds of transaction, or over one): (status, sentence, the rule's name, the
    paths)."""
    out = [(x["status"], sentence(r, x, part["scope"]), x["name"], x["paths"]) for x in part["rules"]]
    thm = "reachable" if part["scope"] == "all" else "obeys_" + part["scope"]
    if part["codeFixed"]:
        out.append(("shown", T("The code never changes.", "Код никогда не меняется."), thm, []))
    if part["form"]:
        out.append(("shown", T("The data always keeps the form the code reads (the fields below): no message leaves data the code cannot read.",
                               "Данные всегда сохраняют вид, который читает код (поля ниже): ни одно сообщение не оставит данных, которых код не прочтёт."),
                    "reachable", []))
    elif part["proved"] and part["scope"] == "all" and r["fields"] and not r["invariant"] and not r["probe"].get("large"):
        out.append(("NOT shown", T("That the data always keeps the form the code reads.", "Что данные всегда сохраняют вид, который читает код."), "Inv", []))
    return out


def trusted(r: dict, part: dict) -> list[str]:
    """The fields the rules shown rest on (keys, addresses) that are not shown to be safe themselves."""
    norm = lambda x: json.loads(json.dumps(x))
    used = [norm(standard_names.own_place((k, y))) for x in part["rules"] if x["status"] == "shown" for k, y in x["who"] if k not in (*standard_orders.SIBLINGS, "senderIn", "self")]
    kept = {x["field"]: x for x in part["rules"] if x["topic"] == "field"}
    whole = next((x for x in part["rules"] if x["topic"] == "data"), None)
    out = []
    for i, f in enumerate(norm(r["fields"])):
        x = kept.get(i, whole)
        if f["place"] in used and x is not None and x["status"] != "shown":
            out.append(f"`field{i}`")
    return out


def brief(r: dict) -> str:
    """The lines for the terminal."""
    w.LANG = "en"
    good = [p for p in r["parts"] if p["proved"]]
    out = [f"PROVED: every rule marked `shown` ({', '.join(p['module'] for p in good)})" +
           ("" if good[0]["scope"] == "all" else ", of the kinds of message named only") if good else
           "NOT PROVED: no rule was shown" + ("" if r["probe"]["complete"] else " (the tool could not follow every path)")]
    out += [f"  assumed: {what}" for what in r.get("assumed", []) if good]
    for part in r["parts"]:
        if part["scope"] != "all":
            out.append({"ext": "  an external message:", "int": "  an internal message:"}[part["scope"]])
        for status, text, name, paths in rows(r, part):
            s = status if part["proved"] or status == "NOT shown" else "not run"
            out.append(f"  {s:<10} {text.replace('`', '')} [{name}]" + (f" on {', '.join(paths)}" if paths else ""))
    for status, text, name, paths in gas_rows(r):
        out.append(f"  {status:<10} {text.replace('`', '')} [{name}]" + (f" on {', '.join(paths)}" if paths else ""))
    if "answers" in r:
        said = {q["topic"]: q["en"]["remark"].replace("`", "") for q in r.get("questions", [])}
        out.append("  " + "; ".join(f"{standard_answers.title(t)} {standard_answers.label(v, t)}" + (f" ({m})" if (m := said.get(t)) else "") for t, v in r["answers"].items()))
    return "\n".join(out)


def offsets(after: list) -> list[str]:
    """The offsets the trees of a path may give the field after the parts `after` (TvmLean/Proofs/Check/MapReport.lean): an
    address that may be none has the length of the path at hand, or none known."""
    outs = [("", 0)]
    for part in after:
        new = []
        for base, n in outs:
            here = f"{base}~{n}" if base else str(n)
            if isinstance(part, int):
                new.append((base, n + part))
            elif part in ("optAddr", "msgAddr"):
                new += [(base, n + 267), (base, n + 2), (here, 0)]
            else:
                new.append((here, 0))
        outs = new
    return [f"{base}~{n}" if base else str(n) for base, n in outs]


def map_of(r: dict) -> dict:
    """The paths of the probe as the maps `tools/contract-map/report.py` puts in words, the fields named as here."""
    w.NAMES = w.Names()
    maps: dict = {}
    for p in r["paths"]:
        if "path" not in p:
            continue
        k = "ext" if p["kind"] == "external" else "int"
        t = json.loads(json.dumps(p["path"]))
        if "trail" not in t:
            continue
        t["constructor"] = p["id"]
        # (that a number is one of 257 bits: every number is)
        t["trail"] = [c for c in t["trail"] if "cond" not in c or not any(
            w.num(x) is not None and abs(w.num(x)) == 2 ** 256 for x in w.walk(c["cond"]) if w.tag(x) == "n")]
        if k == "ext":
            # (an external message that commits without ACCEPT leaves nothing: such a run is no transaction)
            t["trail"].append({"event": "ACCEPT"})
        maps.setdefault(k, {"namespace": k, "paths": [], "loops": [], "axioms": []})["paths"].append(t)
    for m in maps.values():
        for p in m["paths"]:
            rep.prepare(p)
            for l in p["layouts"]:
                if l["cell"] != "body":
                    w.NAMES.see(l)
    for i, f in enumerate(r["fields"]):
        for off in offsets(f["place"][0]):
            w.NAMES.given.setdefault(("data", off), f"field{i}")
    rep.name_args(maps)
    w.NAMES.finish()
    return maps


def sent_by(r: dict, maps: dict):
    """The messages each path sends, as standard_orders.py says them: read off its trees, or said by standard_large.py."""
    paths = {p["constructor"]: p for m in maps.values() for p in m["paths"]}

    def of(i: str) -> list[dict]:
        said = next((p["orders"] for p in r["paths"] if p["id"] == i and "orders" in p), None)
        return said if said is not None else standard_orders.orders_of(paths[i]) if i in paths else []
    return of


def answers(r: dict, maps: dict | None = None) -> list[dict]:
    r = json.loads(json.dumps(r))
    maps = map_of(r) if maps is None else maps
    paths = {p["constructor"]: p for m in maps.values() for p in m["paths"]}
    return standard_answers.Answers(r, field_of, who_words, kind_words, sent_by(r, maps), lambda i: rep.op_of(paths[i]) if i in paths else None).all()


def questions(r: dict) -> list[dict]:
    """The answers with their words, for the JSON."""
    out: dict = {}
    for w.LANG in ("en", "ru"):
        for a in answers(r):
            x = out.setdefault(a["topic"], {k: a[k] for k in ("topic", "verdict", "paths", "rules", "answers", "needs")})
            conditions = {"conditions": a["conditions"]} if a["conditions"] else {}
            x[w.LANG] = {"question": standard_answers.title(a["topic"]), "answer": standard_answers.label(a["verdict"], a["topic"]), "remark": a["remark"],
                         "text": [*filter(None, [standard_answers.means(a["verdict"])]), *a["text"]], "look": a["look"]} | conditions
    return list(out.values())


def counted(all_: list[dict]) -> list[str]:
    """How many of the questions are proved, before the table."""
    n = {v: sum(a["verdict"] == v for a in all_) for v in ("proved", "if", "open", "unseen")}
    if n["proved"] == len(all_):
        return [T(f"**All {len(all_)} answers are proved.**", f"**Все ответы доказаны: {n['proved']} из {len(all_)}.**")]
    out = [T(f"**Proved: {n['proved']} of {len(all_)} answers.**", f"**Доказано ответов: {n['proved']} из {len(all_)}.**")]
    if n["if"]:
        out.append(T(f"Proved under a condition: {n['if']}. The condition stands beside the answer: whether it holds, the tool did not prove.",
                     f"Доказано с условием: {n['if']}. Условие стоит рядом с ответом: выполнено ли оно, инструмент не доказал."))
    if n["open"]:
        out.append(T(f"Not proved: {n['open']}. This does not mean that holes were found: the tool could not confirm that it is safe there. Look at these places by hand.",
                     f"Не доказано: {n['open']}. Это не значит, что найдены дыры: инструмент не смог подтвердить, что там безопасно. Эти места надо посмотреть руками."))
    if n["unseen"]:
        out.append(T(f"Not looked at: {n['unseen']}.", f"Не проверено: {n['unseen']}."))
    return out


STRANGER = ("A stranger is anyone whose address or key is not in the data of the contract.", "Посторонний — тот, чьего адреса или ключа нет в данных контракта.")


def by_configuration(r: dict) -> bool:
    """Whether a rule shown has a name the network's configuration says."""
    return any(standard_names.configured((k, x)) for p in r["parts"] for q in p["rules"] if q["status"] == "shown" for k, x in q["who"])


def glossary(r: dict, all_: list[dict]) -> list[str]:
    """The words of the answers that say something exact, but `a stranger` (`STRANGER`)."""
    has = {a["verdict"] for a in all_}
    return [f"- {x}" for x in (
        T("**Those in the data are trusted here.** If one of them is a contract (a token wallet, say), whoever can make it write acts through it.",
          "**Тем, кто в данных есть, здесь верят.** Если это другой контракт (например, кошелёк жетонов), через него действует и тот, кто может заставить его написать."),
        by_configuration(r) and T("**So are those the network's configuration names** where the contract looks for them: the elector, the validators. What the configuration says, the validators decide by their votes.",
                                  "**Тем, кого называет конфигурация сети**, если контракт смотрит туда, тоже верят: избирателю (elector), валидаторам. Что в ней написано, решают голосованием валидаторы."),
        r["fields"] and T("**`field0`** and the like are places in the data of the contract, by names of ours.", "**`field0`** и подобные — места в данных контракта; имена дали мы."),
        any(p["id"] in a["paths"] and p["kind"] == "internal" for a in all_ for p in r["paths"]) and T("**An operation** is the number a message of another contract begins with: by it the contract tells what it is asked for.",
                                            "**Операция** — число, с которого начинается сообщение другого контракта: по нему контракт решает, что от него хотят."),
        "proved" in has and T("**Proved** means: true of every message, in every order, in every state the contract can reach. It is a theorem about the code itself, checked by the program Lean 4.",
                              "**Доказано** значит: верно для любых сообщений, в любом порядке, в любом состоянии, в которое контракт может попасть. Это теорема о самом коде, её проверила программа Lean 4."),
        "if" in has and T("**Proved, but only if** means: the theorem is there, and the answer follows from it if the condition holds. Whether it does, the tool did not prove.",
                          "**Доказано, но только если** значит: теорема есть, и ответ из неё следует, если выполнено условие. Выполнено ли оно, инструмент не доказал."),
        "open" in has and T("**Not proved** means: the tool could not confirm that it is safe. It did not find a hole by that, nor does it promise that there is none.",
                            "**Не доказано** значит: инструмент не смог подтвердить, что здесь безопасно. Дыру он этим не нашёл, но и не обещает, что её нет."),
        "unseen" in has and T("**Not looked at** means: nothing follows, neither good nor bad.", "**Не проверено** значит: ничего не следует, ни хорошего, ни плохого.")) if x]


def first_screen(r: dict, maps: dict) -> list[str]:
    """The answers, for a person who does not program (standard_answers.py): how many are proved, the table, then what to look at by hand, and what is proved.
    The names of the rules and the places in the code are among the details (`where`)."""
    sent = sent_by(r, maps)

    def path_words(i: str, topic: str) -> list[str]:
        """What the path does; of the messages it sends what they order, if that is asked."""
        orders = list(dict.fromkeys(f"  - {T('this message', 'это сообщение')}: {o['words'][standard_orders.lang()]}" for o in sent(i))) if topic == "orders" else []
        if i in r.get("pathWords", {}):
            p = next(p for p in r["paths"] if p["id"] == i)
            of = p.get("wordsOf", {})
            # (asked for who can change a key or an address the answer rests on: what it does to the data)
            said = of.get({"ton": "ton", "code": "code", "orders": "orders", "answers": "answers"}.get(topic), of.get("data"))
            return ["- " + T(*x) if n == 0 else "  - " + T(*x) for n, x in enumerate(said)] if said else ["- " + T(*r["pathWords"][i])]
        k = i.rstrip("0123456789")
        one = {k: dict(maps[k], paths=[p for p in maps[k]["paths"] if p["constructor"] == i])} if k in maps else {}
        # (that nobody is asked is what the tool saw, no theorem)
        anyone, seen = T("- **Anyone** — ", "- **Кто угодно** — "), T("- **Anyone, as far as the tool saw** — ", "- **Кто угодно, насколько увидел инструмент** — ")
        return [re.sub(r" ?<sub>\([^<]*\)</sub>", "", l).replace(anyone, seen) for l in rep.summary(one)[2:] if l] + orders
    all_ = answers(r, maps)
    label = lambda a: standard_answers.label(a["verdict"], a["topic"])
    out = [" ".join(counted(all_)), "", T("| Question | Answer |", "| Вопрос | Ответ |"), "|---|---|"]
    out += [f"| {standard_answers.title(a['topic'])} | **{label(a)}**" + (
        {"proved": "; ", "if": " "}.get(a["verdict"], ": ") + a["remark"] if a["remark"] else "") + " |" for a in all_] + [""]
    out += [T(*STRANGER) + (T(" Nor does the network's configuration name them where the contract looks for a name.",
                              " И кого не называет конфигурация сети там, где контракт ищет имя.") if by_configuration(r) else ""), ""]
    todo, done = [a for a in all_ if a["verdict"] in ("open", "unseen")], [a for a in all_ if a["verdict"] == "proved"]
    for a in sorted(todo, key=lambda a: a["verdict"] != "open"):
        if a is min(todo, key=lambda a: a["verdict"] != "open"):
            out += ["## " + T("What is not proved, and what to look at", "Что не доказано и что посмотреть"), ""]
        out += [f"### {standard_answers.title(a['topic'])}", "", f"**{label(a)}.** {standard_answers.means(a['verdict'])}", ""]
        if a["look"]:
            out += [T("**Look at the code by hand:** ", "**Посмотрите в коде руками:** ") + a["look"], ""]
        out += [f"- {x}" for x in a["text"]] + [""]
        most = 12 if r.get("pathWords") else 3
        if a["paths"]:
            out += [T("**The places:**", "**Эти места:**"), ""]
        for i in a["paths"][:most]:
            lines = path_words(i, a["topic"])
            out += lines or [f"- {i}"]
        if len(a["paths"]) > most:
            out.append("- " + T("and more: ", "и ещё: ") + ", ".join(a["paths"][most:most + 9]) + (" …" if len(a["paths"]) > most + 9 else ""))
        if a["paths"]:
            out.append("")
        if a.get("answers"):
            out += [T("**Harmless answers.** Harmless in this sense, and that is proved: ", "**Безобидные ответы.** Безобидные вот в каком смысле, и это доказано: ") + T(
                *(x[0].lower() + x[1:] for x in standard_answers.Answers.ONLY)), "",
                T("It does not mean more: if whoever wrote is itself a contract that obeys this one, an answer may be an order to it. And what the answer says, below, is read off the code, not proved.",
                  "Большего это не значит: если написал другой контракт, который слушается этого, ответ может быть для него приказом. А что в ответе, ниже, прочитано по коду, а не доказано."), ""]
            for i in a["answers"]:
                out += path_words(i, "answers") or [f"- {i}"]
            out.append("")
    for i, a in enumerate(some := [a for a in all_ if a["verdict"] == "if"]):
        out += ["## " + T("What is proved, but only under a condition", "Что доказано, но только с условием"), ""] if i == 0 else []
        out += [f"### {standard_answers.title(a['topic'])}", "", f"**{label(a)}** {a['remark']}.", "", standard_answers.Answers.proved(a["text"][0]), ""]
        out += [f"- {x}" for x in a["text"][1:]] + [""] * bool(a["text"][1:])
    if done:
        out += ["## " + T("What is proved", "Что доказано"), ""]
    for a in done:
        out += [f"### {standard_answers.title(a['topic'])}", "", f"**{label(a)}**{': ' + a['remark'] if a['remark'] else ''}. {a['text'][0]}", ""]
        out += [f"- {x}" for x in a["text"][1:]] + ([""] if a["text"][1:] else [])
    out += ["## " + T("What these words mean", "Что значат эти слова"), "", *glossary(r, all_), ""]
    out += ["## " + T("What these answers do not cover", "Чего эти ответы не говорят"), ""] + [f"- {x}" for x in standard_answers.limits()] + [""]
    return out


def where(r: dict, maps: dict) -> list[str]:
    """What the first screen leaves out: which rules each answer rests on."""
    rested = [a for a in answers(r, maps) if a["rules"]]
    return ["## " + T("Which rules the answers rest on", "На каких правилах стоят ответы"), "", T("| Question | Rules |", "| Вопрос | Правила |"), "|---|---|"] + [
        f"| {standard_answers.title(a['topic'])} | {', '.join(f'`{x}`' for x in a['rules'])} |" for a in rested] + [""] if rested else []


def page(r: dict, lang: str) -> str:
    w.LANG = lang
    r = json.loads(json.dumps(r))
    name = r["name"]
    r["code"] = r["code"] if len(r["code"]) <= 80 else r["code"][:40] + "…"
    out = [f"# {name}: " + T("what is proved of it", "что о нём доказано"), ""]
    out += [T("The tool read the bytecode alone: no source, no description by the author.", "Инструмент читал только сам байткод: без исходника и без описаний автора."), ""]
    rested = []
    try:
        maps = map_of(r)
        out += first_screen(r, maps)
        rested = where(r, maps)
    except Exception as ex:  # (the answers are a reading: the statements stand without them)
        out += [T("The tool could not put the answers in words", "Инструмент не смог сформулировать ответы") + f": {type(ex).__name__} {ex}", ""]
    out += ["---", "", T("The rest of the page is the detail: every statement with the name of its rule, and the places in the code.", "Дальше — подробности: каждое утверждение с именем правила и места в коде."), "",
            T(f"The code: `{r['code']}`, its hash: `{r['hash']}`.", f"Код: `{r['code']}`, его хэш: `{r['hash']}`."), "", *rested]
    good = [p for p in r["parts"] if p["proved"]]
    if r.get("library") and good:
        out += [T(f"The code of the account is the library cell of this code. **Assumed, not proved:** in the libraries of every transaction the hash "
                  f"`{r['hash']}` is that of this code or absent (anything else is a SHA-256 collision); the global version is 9 or later.",
                  f"Код счёта — библиотечная ячейка этого кода. **Принято без доказательства:** в библиотеках каждой транзакции под хэшем "
                  f"`{r['hash']}` лежит сам этот код или ничего (иное было бы коллизией SHA-256); глобальная версия не ниже 9."), ""]
    if not r["probe"]["complete"]:
        out += [T("**The tool could not follow every path of this code: nothing is said of the contract as a whole.** " if good else
                  "**The tool could not follow every path of this code: nothing is proved.** What it saw is below, as a hint only.",
                  "**Инструмент не смог пройти все пути этого кода: о контракте целиком ничего не утверждается.** " if good else
                  "**Инструмент не смог пройти все пути этого кода: ничего не доказано.** Ниже то, что он увидел, только как подсказка."), ""]
    for part in r["parts"]:
        scope = part["scope"]
        all_rows = rows(r, part)
        shown = [x for x in all_rows if x[0] == "shown"]
        what = {"ext": T("an external message", "внешнего сообщения"), "int": T("an internal message", "внутреннего сообщения")}.get(scope)
        if part["proved"]:
            out += ["## " + (T("The rules proved", "Доказанные правила") if scope == "all" else T(f"The rules proved of {what}", f"Доказанные правила для {what}")), "",
                    T("For every state the contract can reach, every message and every order of transactions, checked by the Lean 4 kernel:",
                      "Для всех состояний, в которые контракт может попасть, любых сообщений и любого порядка транзакций; проверено ядром Lean 4:")
                    if scope == "all" else
                    T(f"For every transaction with {what}, whatever is in the data, checked by the Lean 4 kernel. Of other messages nothing is said, "
                      "so that `never` and `only` here mean: not by such a message.",
                      f"Для любой транзакции от {what}, что бы ни было в данных; проверено ядром Lean 4. О других сообщениях ничего не сказано: "
                      "«никогда» и «только» здесь значат «не таким сообщением»."), ""]
            out += [f"- {t} <sub>({n})</sub>" for _, t, n, _ in shown] + [""]
        elif r["probe"]["complete"] or scope != "all":
            out += ["## " + T("Nothing proved", "Ничего не доказано") + ("" if scope == "all" else ": " + what), "",
                    T("The run that proves the rules did not finish; the tool's report is in the JSON (`failure`).",
                      "Запуск, доказывающий правила, не прошёл; отчёт — в JSON (`failure`)."), ""]
        bad = [x for x in all_rows if x[0] == "NOT shown"]
        if bad:
            out += ["## " + T("Not shown", "Не показано") + ("" if scope == "all" else ": " + what), "",
                    T("The tool did not show these; on the paths named the message does it without them, as far as the tool sees. That is no "
                      "proof of a fault: a contract may mean it so. Look at the paths.",
                      "Этого инструмент не показал: на названных путях сообщение делает это без них, насколько он видит. Это не "
                      "доказательство ошибки: так может быть и задумано. Смотрите пути."), ""]
            for _, t, n, ps in bad:
                more = f" <sub>({n}" + (": " + ", ".join(ps[:12]) + (" …" if len(ps) > 12 else "") if ps else "") + ")</sub>"
                out.append(f"- {t}{more}")
            out.append("")
        weak = trusted(r, part)
        if part["proved"] and weak:
            f = ", ".join(weak)
            out += [T(f"**Mind {f}**: the rules above rest on what is there, and it is not shown that only the right messages change it: "
                      "whoever can change it can do all they allow.",
                      f"**Обратите внимание на {f}**: правила выше опираются на то, что там записано, а что это меняют только те, кому можно, "
                      "не показано: кто может его изменить, может и всё, что они разрешают."), ""]
    gas = gas_rows(r)
    if gas:
        out += ["## " + T("Who pays", "Кто платит"), "",
                T("Of every run on an external message, also of those that fail; from any data, not only the form below:",
                  "О каждом запуске от внешнего сообщения, и о тех, что падают; от любых данных, не только вида ниже:"), ""]
        out += [f"- **{T('proved', 'доказано') if s == 'shown' else T('not shown', 'не показано')}**: {t} <sub>({n})</sub>" for s, t, n, _ in gas] + [""]
        if any(s == "shown" for s, _, _, _ in gas):
            out += [T("Read off the model, no theorem: only `ACCEPT` and `SETGASLIMIT` make an account pay for an external message.",
                      "Прочитано в модели, не теорема: платить за внешнее сообщение счёт заставляют только `ACCEPT` и `SETGASLIMIT`."), ""]
        if r.get("failsPaid"):
            out += [T(f"After it has paid, a run may fail with the codes {', '.join(r['failsPaid'])} before anything is saved (what the tool met on its way, "
                      "not a theorem; running out of gas besides).",
                      f"Заплатив, запуск ещё может упасть с кодами {', '.join(r['failsPaid'])} до того, как что-либо сохранится (что инструмент встретил по пути, "
                      "не теорема; кроме того, может кончиться газ)."), ""]
    if r.get("pathWords"):
        out += ["## " + T("Where in the code to look", "Где это в коде"), "",
                T("What the contract does when others write than those its data name by an address or a key, as far as the tool saw. " +
                  ("Whatever is not here it does only when told by one of those: that is proved, as far as the rules above say it. (Of what they do not say, a signature on a part of the message, a message that came back, "
                   "the answers speak.)" if good else "Nothing is proved: this is what the tool saw."),
                  "Что контракт делает, когда ему пишет не тот, чей адрес или ключ лежит в его данных, насколько увидел инструмент. "
                  + ("Всё, чего здесь нет, он делает только по слову кого-то из них: это доказано в том смысле, какой дан правилам выше. (О том, чего они не говорят, — подпись на части сообщения, вернувшееся сообщение, — "
                     "сказано в ответах.)" if good else "Ничего не доказано: это то, что увидел инструмент.")), "",
                T("An operation is the number a message from another contract starts with (its first 32 bits). In brackets the place in the code: the cell by its references, then the bit.",
                  "Операция — число, с которого начинается сообщение другого контракта (первые 32 бита). В скобках место в коде: ячейка по ссылкам, затем бит."), ""]
        out += [f"- {T(*x)}" for x in r["pathWords"].values()] + [""]
    if r["probe"].get("stopped"):
        out += ["## " + T("Where it stopped", "Где остановился"), ""] + [
            f"- {T({'ext': 'an external message', 'int': 'an internal message', 'tt': 'a tick-tock transaction'}[k], {'ext': 'внешнее сообщение', 'int': 'внутреннее сообщение', 'tt': 'транзакция tick-tock'}[k])}: `{x[:300]}`"
            for k, l in r["probe"]["stopped"].items() for x in dict.fromkeys(l)] + [""]
    try:
        does = [] if r["probe"].get("large") else rep.summary(map_of(r))
    except Exception as ex:  # (the words are a help: the statements stand without them)
        does = [T("The tool could not put the paths in words", "Инструмент не смог описать пути словами") + f": {type(ex).__name__} {ex}", ""]
    loops = [p["id"] for p in r["paths"] if any(a.get("kind") == "list" and w.tag(a.get("from")) == "v"
                                                for a in p.get("path", {}).get("outcome", {}).get("actions", []))]
    if loops:
        does.append(T(f"On {', '.join(loops)} the contract also sends messages it puts together in a loop: tools/contract-map tells which.",
                      f"На {', '.join(loops)} контракт ещё отправляет сообщения, которые собирает в цикле: какие, скажет tools/contract-map."))
        does.append("")
    if does:
        out += ["## " + T("What the messages do, path by path", "Что делают сообщения, по путям"), "",
                T("As the tool read it off the code. Of this only the rules above are proved.",
                  "Как инструмент прочёл по коду. Из этого доказаны только правила выше."), ""] + does
    if r["fields"]:
        out += ["## " + T("What it stores", "Что хранит"), "",
                T("| field | bits before it | what it is |", "| поле | перед ним | что это |"), "|---|---|---|"]
        for i, f in enumerate(r["fields"]):
            after, part = f["place"]
            fixed = sum(x for x in after if isinstance(x, int))
            var = [x for x in after if not isinstance(x, int)]
            names = {"coins": T("an amount", "сумма"), "optAddr": T("an address or none", "адрес или пусто"), "msgAddr": T("an address or none", "адрес или пусто")}
            pos = str(fixed) + ("" if not var else " + " + " + ".join(names[v] for v in var))
            out.append(f"| `field{i}` | {pos} | " + (T("a list of addresses (a dictionary)", "список адресов (словарь)") if str(i) in r.get("dicts", {}) else
                                                     kind_words(f['kind'], part)) + " |")
        out += ["", T("Only the addresses and keys the contract compares who writes with; the names are ours.",
                      "Только адреса и ключи, с которыми контракт сверяет, кто пишет; имена наши.") if r["probe"].get("large") else
                T("Only the fields the code reads one after another from the start of the data; the names are ours.",
                  "Только поля, которые код читает подряд с начала данных; имена наши."), ""]
    if r["notes"]:
        out += ["## " + T("Seen, not proved", "Замечено, не доказано"), ""] + [f"- {T(*n)}" for n in r["notes"]] + [""]
    out += ["## " + T("What else this page does not say", "О чём ещё эта страница не говорит"), "",
            "- " + T("That a message is accepted: only what follows if it is.", "Что сообщение будет принято: только что из этого следует."),
            "- " + T("The sum of several messages sent at once: a rule on amounts is about each of them.",
                     "О сумме нескольких сообщений, отправленных сразу: правило о суммах — о каждом из них."),
            "- " + T("An internal message may be sent twice by its sender: the replay rule is about external ones.",
                     "Внутреннее сообщение отправитель может послать дважды: правило о повторе — о внешних."), ""]
    out += ["## " + T("How it was checked", "Как проверено"), ""]
    for part in good:
        thms = {"ext": "`obeys_ext`", "int": "`obeys_int`"}.get(part["scope"], "`reachable`, `obeys`, `obeys_tickTock`" + (
            ", `no_replay`" if any(x["topic"] == "replay" and x["status"] == "shown" for x in part["rules"]) else "") + (
            ", `no_replay_inside`" if any(x["topic"] == "inside" and x["status"] == "shown" for x in part["rules"]) else ""))
        out.append("- " + T(f"The theorems {thms} of the module `{Path(part['module']).name}`, written by the tool; axioms: `propext`, "
                            "`Classical.choice`, `Quot.sound`.",
                            f"Теоремы {thms} модуля `{Path(part['module']).name}`, который написал инструмент; аксиомы: `propext`, "
                            "`Classical.choice`, `Quot.sound`."))
        if not part["codeFixed"]:
            out.append("- " + T("They are about the time while the code is this one: what a new code does nobody knows here.",
                                "Они — о времени, пока код этот: что будет делать новый код, здесь неизвестно."))
        if part["form"]:
            out.append("- " + T("They hold from a start state whose data has the form above; check the account's data with `--data`.",
                                "Они верны от начального состояния, данные которого имеют вид, указанный выше; данные счёта проверяет `--data`."))
    if r["probe"].get("large"):
        if good:
            out.append("- " + T("They are about data that are an ordinary cell, whatever is in it, and say that they stay one: of a library cell in the place of the data they say nothing.",
                                "Они — о данных в обычной ячейке, что бы в ней ни было, и утверждают, что она такой и остаётся: о библиотечной ячейке на месте данных они не говорят."))
        out.append("- " + T(f"{r['seconds']} s in all.", f"Всего {r['seconds']} с."))
        return "\n".join(out) + "\n"
    out.append("- " + T(f"{len(r['paths'])} paths of internal and external messages that take effect; {r['seconds']} s in all.",
                        f"{len(r['paths'])} путей внешних и внутренних сообщений, которые срабатывают; всего {r['seconds']} с."))
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    # standard_page.py RESULT.standard.json [en|ru]: the page again
    print(page(json.load(open(sys.argv[1])), sys.argv[2] if len(sys.argv) > 2 else "en"))
