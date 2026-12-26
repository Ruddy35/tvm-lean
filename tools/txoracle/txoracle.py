#!/usr/bin/env python3
"""C++ oracle for whole transactions: the TON transaction emulator (`emulator/emulator-extern.cpp`,
`TransactionEmulator::emulate_transaction`, which runs the phases of `crypto/block/transaction.cpp`
as the collator does) through `libemulator.so` of the reference build.

Reads one JSON object per line on stdin and writes one per line on stdout:
  in:  {"config": <b64 BOC of the config dictionary>, "account": <b64 BOC of a ShardAccount>,
        "msg": <b64 BOC of a Message>, "utime": n, "lt": n, "rand_seed": <64 hex digits>,
        "libs": <b64 BOC of the library dictionary, optional>, "ignore_chksig": bool (optional),
        "tick_tock": "tick" or "tock" (optional: a tick-tock transaction, no message)}
  out: the emulator's JSON answer: {"success": true, "transaction": b64, "shard_account": b64, ...},
       {"success": false, "external_not_accepted": true, "vm_exit_code": n, ...} or
       {"success": false, "error": "..."}
With --isolate a request that kills the process (C++ aborts on an exception nothing catches, a null
reference) answers {"success": false, "aborted": true}, and the others go on in a new process.
The library: TVMLEAN_EMULATOR_LIB (default: libemulator.so of TVMLEAN_TON_BUILD/emulator)."""
import ctypes
import json
import os
import sys


def load():
    path = os.environ.get("TVMLEAN_EMULATOR_LIB") or os.path.join(
        os.environ.get("TVMLEAN_TON_BUILD", ""), "emulator", "libemulator.so")
    lib = ctypes.CDLL(path)
    lib.transaction_emulator_create.restype = ctypes.c_void_p
    lib.transaction_emulator_create.argtypes = [ctypes.c_char_p, ctypes.c_int]
    for name, args in [("transaction_emulator_set_unixtime", [ctypes.c_void_p, ctypes.c_uint32]),
                       ("transaction_emulator_set_lt", [ctypes.c_void_p, ctypes.c_uint64]),
                       ("transaction_emulator_set_rand_seed", [ctypes.c_void_p, ctypes.c_char_p]),
                       ("transaction_emulator_set_libs", [ctypes.c_void_p, ctypes.c_char_p]),
                       ("transaction_emulator_set_ignore_chksig", [ctypes.c_void_p, ctypes.c_bool]),
                       ("transaction_emulator_set_config", [ctypes.c_void_p, ctypes.c_char_p])]:
        f = getattr(lib, name)
        f.restype = ctypes.c_bool
        f.argtypes = args
    lib.transaction_emulator_emulate_transaction.restype = ctypes.c_void_p
    lib.transaction_emulator_emulate_transaction.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lib.transaction_emulator_emulate_tick_tock_transaction.restype = ctypes.c_void_p
    lib.transaction_emulator_emulate_tick_tock_transaction.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_bool]
    lib.transaction_emulator_destroy.argtypes = [ctypes.c_void_p]
    lib.string_destroy.argtypes = [ctypes.c_void_p]
    lib.emulator_set_verbosity_level.argtypes = [ctypes.c_int]
    lib.emulator_set_verbosity_level(0)
    return lib


def emulate(lib, req):
    em = lib.transaction_emulator_create(req["config"].encode(), 0)
    if not em:
        return {"success": False, "error": "cannot create the emulator (config)"}
    try:
        ok = (lib.transaction_emulator_set_unixtime(em, req["utime"])
              and lib.transaction_emulator_set_lt(em, req["lt"])
              and lib.transaction_emulator_set_rand_seed(em, req["rand_seed"].encode())
              and lib.transaction_emulator_set_ignore_chksig(em, bool(req.get("ignore_chksig", False)))
              and (not req.get("libs") or lib.transaction_emulator_set_libs(em, req["libs"].encode())))
        if not ok:
            return {"success": False, "error": "cannot set the emulator parameters"}
        tt = req.get("tick_tock")
        if tt:
            p = lib.transaction_emulator_emulate_tick_tock_transaction(em, req["account"].encode(), tt == "tock")
        else:
            p = lib.transaction_emulator_emulate_transaction(em, req["account"].encode(), req["msg"].encode())
        res = json.loads(ctypes.string_at(p).decode())
        lib.string_destroy(p)
        res.pop("vm_log", None)
        return res
    finally:
        lib.transaction_emulator_destroy(em)


def isolated(lib, lines):
    """The answers for `lines`, computed in child processes: one goes on until a request kills it (with TVMLEAN_COVERAGE, for the
    coverage of the C++, it answers one request and ends by the `exit` of C, where gcov writes its counters)."""
    i, coverage = 0, bool(os.environ.get("TVMLEAN_COVERAGE"))
    while i < len(lines):
        r, w = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(r)
            ctypes.CDLL(None).prctl(4, 0, 0, 0, 0)  # PR_SET_DUMPABLE: no core dump, a second each
            os.dup2(os.open(os.devnull, os.O_WRONLY), 2)
            with os.fdopen(w, "w") as out:
                for line in lines[i:i + 1] if coverage else lines[i:]:
                    print(json.dumps(emulate(lib, json.loads(line))), file=out, flush=True)
            if coverage:
                ctypes.CDLL(None).exit(0)
            os._exit(0)
        os.close(w)
        with os.fdopen(r) as answers:
            for answer in answers:
                if answer.endswith("\n"):
                    yield answer.strip()
                    i += 1
        if os.waitpid(pid, 0)[1] != 0 and i < len(lines):
            yield json.dumps({"success": False, "aborted": True})
            i += 1


def main():
    lib = load()
    if "--isolate" in sys.argv[1:]:
        for answer in isolated(lib, [line for line in sys.stdin if line.strip()]):
            print(answer, flush=True)
        return
    for line in sys.stdin:
        if line.strip():
            print(json.dumps(emulate(lib, json.loads(line))), flush=True)


if __name__ == "__main__":
    main()
