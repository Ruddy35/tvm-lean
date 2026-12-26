"""Names of `Tx.Who` that are no address of the data as it lies there: an account known by its number, a key of a dictionary, and those the configuration of the
network says (`Tx.Where`, TvmLean/Proofs/Tx/Standard.lean). In words, and with what is assumed.

Names by a number, or read in another cell than the data's first (`Tx.Where`): `("account", (cell, place, workchain))` (a number, "mine": the contract's own,
None: any), `("listedIn", (cell, place of the bit of the dictionary, its reference, how it is asked, workchain))` (`Tx.ListKey`: "address", "account", "both"),
`("signerAt", (cell, place of the key, what is signed))`, `("signerIn", (cell, place of the bit of the dictionary, its reference, bits of its keys, bit of the
public key in a value, what is signed))`; the cell: `("data", references)`, or `("config", references, parameter)`: one of the network's configuration.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "contract-map"))
from words import T  # noqa: E402

IN_CELL = ("account", "listedIn", "signerAt", "signerIn")
SIGNERS = ("signer", "signerAt", "signerIn")


def configured(w) -> bool:
    """Whether the name is one the network's configuration says."""
    return w[0] in IN_CELL and w[1][0][0] == "config"


def any_chain(w) -> bool:
    """Whether the name is a number of an account in any workchain."""
    return w[0] == "account" and w[1][2] is None or w[0] == "listedIn" and w[1][3] == "account" and w[1][4] is None


def in_dictionary(w) -> bool:
    """Whether the name is one of many a dictionary has: who may change that says who they are."""
    return w[0] in ("listed", "listedIn", "signerIn")


def lean_chain(c) -> str:
    return ".any" if c is None else ".mine" if c == "mine" else f"(.num ({c}))"


def lean_in_cell(kind: str, x, place: str) -> str:
    """The `Tx.Who`, one of `IN_CELL`; `place`: its place, written out."""
    cell = f"(.{x[0][0]} {''.join(f'{i} ' for i in x[0][2:])}[{', '.join(map(str, x[0][1]))}])"
    if kind == "account":
        return f".account {cell} {place} {lean_chain(x[2])}"
    if kind == "listedIn":
        return f".listedIn {cell} {place} {x[2]} " + (f"(.account {lean_chain(x[4])})" if x[3] == "account" else f".{x[3]}")
    of, y = x[-1]
    sig = f"(.bits {y})" if of == "bits" else f"(.hash (.{' '.join(map(str, y))}))"
    return f".signerAt {cell} {place} {sig}" if kind == "signerAt" else f".signerIn {cell} {place} {x[2]} {x[3]} {x[4]} {sig}"


def own_place(w) -> tuple | None:
    """The place in the data (in no reference) that says who the name is."""
    kind, x = w
    if kind in ("sender", "signer", "listed"):
        return x if kind == "sender" else x[0]
    return x[1] if kind in IN_CELL and x[0][0] == "data" and not x[0][1] else None


def in_cell_of(w: dict) -> tuple | None:
    """A name of `IN_CELL` from the log (`whoJson`, TvmLean/Proofs/Engine/Whose.lean)."""
    kind = next((k for k in ("account", "list", "keyAt", "keys") if k in w), None)
    if kind is None:
        return None
    j = w[kind]
    cell = ("config", tuple(j["path"]), j["param"]) if "param" in j else ("data", tuple(j["path"]))
    place = (tuple(j["place"]["after"]), j["place"]["part"])
    if kind == "account":
        return "account", (cell, place, j["wc"])
    if kind == "list":
        return "listedIn", (cell, place, j["ref"], j["key"], j["wc"])
    sig = ("bits", w["sig"]["bits"]) if isinstance(w["sig"], dict) else ("hash", tuple(w["sig"]))
    return ("signerAt", (cell, place, sig)) if kind == "keyAt" else ("signerIn", (cell, place, j["ref"], j["n"], j["at"], sig))


# block.tlb: the contracts of the masterchain a parameter names, and whose keys a set of validators has
CONTRACTS = {0: ("the config contract", "контракт конфигурации"), 1: ("the elector", "избиратель, elector"), 2: ("the minter", "минтер"),
             3: ("the fee collector", "сборщик комиссий"), 4: ("the root of the DNS", "корень DNS")}
SETS = {32: ("a validator of the previous set", "валидатора прошлого набора"), 34: ("a validator of the current set", "валидатора текущего набора"),
        36: ("a validator of the next set", "валидатора следующего набора")}
# the place of the keys in a `ValidatorSet` (`validators_ext#12`): the bit of the dictionary, its reference, the bits of its keys, the key in a value
SET_KEYS = ([168], 1, 0, 16, 40)


def words(w, field) -> str:
    """The name, one of `IN_CELL`, in words; `field(place)`: a field of the data."""
    kind, x = w
    (at, path, *param), place = x[0], x[1]
    ref = ".".join(map(str, path))
    if at == "config":
        n = param[0]
        where = T(f"parameter {n} of the network's configuration", f"параметра {n} конфигурации сети")
        inside = where + (T(f" (its reference {ref})", f" (его ссылки {ref})") if path else "")
    else:
        n = None
        inside = T(f"reference {ref} of the data", f"ссылки {ref} данных") if path else field(place)
    chain = lambda c: T(", **in any workchain**", ", **в любом воркчейне**") if c is None else T(" in its own workchain", " в его собственном воркчейне") if c == "mine" else (
        T(" in the masterchain", " в мастерчейне") if c == -1 else T(f" in the workchain {c}", f" в воркчейне {c}"))
    if kind == "listedIn":
        more = chain(x[4]) if x[3] == "account" else ""
        return T(f"a message from one of the list in {inside} (the extensions or plugins of a wallet are such){more}",
                 f"сообщение от одного из списка в {inside} (таковы расширения или плагины кошелька){more}")
    if kind == "account":
        if n in CONTRACTS and not path and list(place[0]) == [] and place[1] == 256:
            who = CONTRACTS[n]
            return T(f"a message from the contract named in {inside} ({who[0]}){chain(x[2]) if x[2] != -1 else ''}",
                     f"сообщение от контракта из {inside} ({who[1]}){chain(x[2]) if x[2] != -1 else ''}")
        return T(f"a message from the account with the number in {inside}{chain(x[2])}", f"сообщение от аккаунта с номером из {inside}{chain(x[2])}")
    bits = T("; the signature covers its bits, not its references", "; подпись покрывает его биты, но не ссылки") if x[-1][0] == "bits" else ""
    if kind == "signerIn" and n in SETS and not path and (list(place[0]), place[1], *x[2:5]) == SET_KEYS:
        return T(f"a message signed by {SETS[n][0]} (a key of {inside}{bits})", f"сообщение с подписью {SETS[n][1]} (ключ из {inside}{bits})")
    bits = f" ({bits[2:]})" if bits else ""
    if kind == "signerAt":
        return T(f"a message signed with the key in {inside}{bits}", f"сообщение с подписью ключа из {inside}{bits}")
    return T(f"a message signed with a key of the dictionary in {inside}{bits}", f"сообщение с подписью ключа из словаря в {inside}{bits}")


def assumed(who: list) -> list[str]:
    """What must stand beside a list with such names: that who controls the configuration is no less than the one it names, and what is assumed of it, or of a
    dictionary of the data."""
    out = []
    if any(configured(w) for w in who):
        out.append(T("**The name comes from the network's configuration, not from this contract.** That whoever writes, or signs, is the one named there is proved. "
                     "That does not mean that nobody can take the place: whoever controls the configuration (the validators, by their votes) can name another there, and that one can then do the same. "
                     "Assumed: the configuration the transaction runs with, and the dictionaries in it, are of ordinary cells, as the network demands.",
                     "**Имя берётся из конфигурации сети, а не из этого контракта.** Что пишет или подписывает именно тот, кто там назван, доказано. "
                     "Это не значит, что занять его место нельзя: кто управляет конфигурацией (валидаторы, голосованием), может назвать там другого, и тот сможет то же самое. "
                     "Допущение: конфигурация, с которой идёт транзакция, и словари в ней состоят из обычных ячеек, как того требует сеть."))
    if any(w[0] in ("signerIn", "listedIn") and not configured(w) for w in who):
        out.append(T("Assumed: the list in the data (a dictionary) is of ordinary cells.", "Допущение: список в данных (словарь) состоит из обычных ячеек."))
    return out
