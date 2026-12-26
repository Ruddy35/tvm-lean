"""A read-only client of the public liteservers (ADNL over TCP, `tonlib`'s protocol): the queries the
collector needs, answers as Python tuples. Needs PyNaCl and pycryptodomex. The servers come from a
global configuration file (https://ton.org/global.config.json)."""
import base64
import hashlib
import os
import socket
import struct
import threading
import time
import zlib

from Cryptodome.Cipher import AES
from Cryptodome.Util import Counter
from nacl.bindings import (crypto_scalarmult, crypto_sign_ed25519_pk_to_curve25519,
                           crypto_sign_ed25519_sk_to_curve25519, crypto_sign_seed_keypair)


def tl_id(decl):
    """The identifier of a TL constructor: CRC-32 of its declaration without parentheses."""
    return struct.pack("<I", zlib.crc32(decl.replace("(", "").replace(")", "").encode()))


ADNL_QUERY = tl_id("adnl.message.query query_id:int256 query:bytes = adnl.Message")
LS_QUERY = tl_id("liteServer.query data:bytes = Object")
LS_ERROR = tl_id("liteServer.error code:int message:string = liteServer.Error")
BLOCK_ID = "tonNode.blockIdExt"


def tl_bytes(b):
    h = bytes([len(b)]) if len(b) < 254 else b"\xfe" + len(b).to_bytes(3, "little")
    b = h + b
    return b + b"\0" * (-len(b) % 4)


class Reader:
    def __init__(self, b):
        self.b, self.p = b, 0

    def raw(self, n):
        self.p += n
        if self.p > len(self.b):
            raise ValueError("short TL answer")
        return self.b[self.p - n:self.p]

    def int(self):
        return struct.unpack("<i", self.raw(4))[0]

    def long(self):
        return struct.unpack("<q", self.raw(8))[0]

    def bytes(self):
        n = self.raw(1)[0]
        h = 1
        if n == 254:
            n, h = int.from_bytes(self.raw(3), "little"), 4
        r = self.raw(n)
        self.raw(-(h + n) % 4)
        return r

    def block(self):
        return (self.int(), self.long(), self.int(), self.raw(32), self.raw(32))


def tl_block(b):
    """(workchain, shard as a signed number, seqno, root hash, file hash)."""
    return struct.pack("<iqi", b[0], b[1], b[2]) + b[3] + b[4]


class LsError(Exception):
    def __init__(self, code, msg):
        super().__init__("%d %s" % (code, msg))
        self.code, self.msg = code, msg


def _ctr(key, iv):
    return AES.new(key, AES.MODE_CTR, counter=Counter.new(128, initial_value=int.from_bytes(iv, "big")))


class Lite:
    def __init__(self, server, timeout=20, min_interval=0.0):
        self.host = socket.inet_ntoa(struct.pack(">i", server["ip"]))
        self.port, self.pub = server["port"], base64.b64decode(server["id"]["key"])
        self.timeout, self.min_interval = timeout, min_interval
        self.sock, self.lock, self.last = None, threading.Lock(), 0.0
        self.calls = 0

    def connect(self):
        s = socket.create_connection((self.host, self.port), self.timeout)
        rnd = os.urandom(160)
        pk, sk = crypto_sign_seed_keypair(os.urandom(32))
        shared = crypto_scalarmult(crypto_sign_ed25519_sk_to_curve25519(sk),
                                   crypto_sign_ed25519_pk_to_curve25519(self.pub))
        chk = hashlib.sha256(rnd).digest()
        enc = _ctr(shared[:16] + chk[16:32], chk[:4] + shared[20:32]).encrypt(rnd)
        self.rx, self.tx = _ctr(rnd[:32], rnd[64:80]), _ctr(rnd[32:64], rnd[80:96])
        key_id = hashlib.sha256(tl_id("pub.ed25519 key:int256 = PublicKey") + self.pub).digest()
        s.sendall(key_id + pk + chk + enc)
        self.sock = s
        self._recv()

    def close(self):
        if self.sock:
            self.sock.close()
        self.sock = None

    def _exact(self, n):
        buf = bytearray()
        while len(buf) < n:
            c = self.sock.recv(min(1 << 20, n - len(buf)))
            if not c:
                raise ConnectionError("closed by the server")
            buf += c
        return self.rx.decrypt(bytes(buf))

    def _recv(self):
        n = int.from_bytes(self._exact(4), "little")
        p = self._exact(n)
        if hashlib.sha256(p[:-32]).digest() != p[-32:]:
            raise ConnectionError("bad checksum")
        return p[32:-32]

    def query(self, data):
        """One query, its answer without the outer envelope; reconnects once."""
        with self.lock:
            for attempt in range(3):
                try:
                    wait = self.last + self.min_interval - time.time()
                    if wait > 0:
                        time.sleep(wait)
                    if not self.sock:
                        self.connect()
                    self.last = time.time()
                    self.calls += 1
                    qid = os.urandom(32)
                    body = ADNL_QUERY + qid + tl_bytes(LS_QUERY + tl_bytes(data))
                    body = os.urandom(32) + body
                    body += hashlib.sha256(body).digest()
                    self.sock.sendall(self.tx.encrypt(len(body).to_bytes(4, "little") + body))
                    while True:
                        r = Reader(self._recv())
                        r.raw(4)
                        if r.raw(32) == qid:
                            break
                    ans = Reader(r.bytes())
                    if ans.b[:4] == LS_ERROR:
                        ans.raw(4)
                        err = LsError(ans.int(), ans.bytes().decode("utf8", "replace"))
                        if err.code == 502 and attempt < 2:  # the server is busy
                            time.sleep(5 * (attempt + 1))
                            continue
                        raise err
                    ans.raw(4)
                    return ans
                except (OSError, ConnectionError, ValueError) as e:
                    self.close()
                    if attempt == 2:
                        raise ConnectionError(str(e))
                    time.sleep(1 + 3 * attempt)

    # the queries

    def masterchain_info(self):
        return self.query(tl_id("liteServer.getMasterchainInfo = liteServer.MasterchainInfo")).block()

    def lookup(self, wc, shard, seqno=None, lt=None, utime=None):
        mode, tail = (1, b"") if seqno is not None else (2, struct.pack("<q", lt)) if lt is not None else (4, struct.pack("<i", utime))
        r = self.query(tl_id("liteServer.lookupBlock mode:# id:tonNode.blockId lt:mode.1?long utime:mode.2?int = liteServer.BlockHeader")
                       + struct.pack("<iiqi", mode, wc, shard, seqno or 0) + tail)
        return r.block()

    def block(self, b):
        r = self.query(tl_id("liteServer.getBlock id:tonNode.blockIdExt = liteServer.BlockData") + tl_block(b))
        r.block()
        return r.bytes()

    def shards(self, b):
        r = self.query(tl_id("liteServer.getAllShardsInfo id:tonNode.blockIdExt = liteServer.AllShardsInfo") + tl_block(b))
        r.block()
        r.bytes()
        return r.bytes()

    def account(self, b, wc, addr):
        """(shard block, shard proof, proof, state) of the account in the state after the block `b`."""
        r = self.query(tl_id("liteServer.getAccountState id:tonNode.blockIdExt account:liteServer.accountId = liteServer.AccountState")
                       + tl_block(b) + struct.pack("<i", wc) + addr)
        r.block()
        return r.block(), r.bytes(), r.bytes(), r.bytes()

    def config_all(self, b, mode=0):
        r = self.query(tl_id("liteServer.getConfigAll mode:# id:tonNode.blockIdExt = liteServer.ConfigInfo")
                       + struct.pack("<i", mode) + tl_block(b))
        r.int()
        return r.block(), r.bytes(), r.bytes()

    def libraries(self, b, hashes, proofs=None):
        """{hash: bag of cells} of the public libraries among `hashes` in the state after the masterchain block `b`
        (at most 16 in one query). The proofs of the state, one for each query, are added to the list `proofs`."""
        out = {}
        for i in range(0, len(hashes), 16):
            part = hashes[i:i + 16]
            r = self.query(tl_id("liteServer.getLibrariesWithProof id:tonNode.blockIdExt mode:# "
                                 "library_list:(vector int256) = liteServer.LibraryResultWithProof")
                           + tl_block(b) + struct.pack("<ii", 0, len(part)) + b"".join(part))
            r.block()
            r.int()
            for _ in range(r.int()):
                h = r.raw(32)
                out[h] = r.bytes()
            r.bytes()
            if proofs is not None:
                proofs.append(r.bytes())
        return out

    def transactions(self, wc, addr, lt, hash_, count):
        r = self.query(tl_id("liteServer.getTransactions count:# account:liteServer.accountId lt:long hash:int256 = liteServer.TransactionList")
                       + struct.pack("<ii", count, wc) + addr + struct.pack("<q", lt) + hash_)
        ids = [r.block() for _ in range(r.int())]
        return ids, r.bytes()
