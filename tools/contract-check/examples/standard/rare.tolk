// Instructions that few codes have, one after another before the check of the owner: `contract-check --standard` must follow
// the run behind all of them (nothing is let go of), and know that the sender is the owner, or the contract itself after a
// random number has changed the seed in its parameters.
struct Storage {
    owner: address
}

fun randomSeedMixed(x: int): void asm "ADDRAND"
fun called(x: int): int asm "<{ INC DUP 3 MULCONST }> PUSHCONT 1 1 CALLXARGS"
fun calledBy(x: int): int asm "<{ INC DUP 3 MULCONST }> PUSHCONT 1 PUSHINT 1 PUSHINT CALLXVARARGS"
fun calledWithAll(x: int): int asm "<{ INC }> PUSHCONT -1 PUSHINT -1 PUSHINT CALLXVARARGS"
fun throwWith(e: int, x: int): void asm(x e) "THROWARGANY"
fun saved(x: int): int asm "<{ INC }> PUSHCONT 8 SETCONTCTRMANY EXECUTE"
fun inTuple(x: int, y: int): int asm "2 PUSHINT TUPLEVAR DUP ISTUPLE DROP 2 PUSHINT UNTUPLEVAR ADD"
fun inGlobal(x: int): int asm "7 PUSHINT SETGLOBVAR 7 PUSHINT GETGLOBVAR"
fun compared(x: int, y: int): int asm "CMP"
fun oneOf(c: bool, x: int, y: int): int asm "CONDSELCHK"
fun slice.loadVar(mutate self): int asm(-> 1 0) "LDVARUINT32"
fun builder.storeVar(mutate self, x: int): self asm "STVARUINT32"
fun loaded(c: cell): cell asm "XLOAD"
fun hashOfBits(s: slice): int asm "SHA256U"

fun onInternalMessage(in: InMessage) {
    var body = in.body;
    if (body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    var n = random.uint256() + random.range(100);
    randomSeedMixed(blockchain.now());
    n = called(saved(n >> 8) >> 8);
    n = calledBy(calledWithAll(n >> 8) >> 8);
    if (n == 6) { throwWith(75, n); }
    n = inTuple(n >> 8, 5) + inGlobal(body.loadVar() >> 8);
    n = oneOf(compared(n, 7) > 0, n, hashOfBits(st.owner as slice) >> 8);
    var b = beginCell();
    b.storeVar(n);
    if (in.senderAddress != contract.getAddress()) {
        assert (in.senderAddress == st.owner) throw 73;
    }
    debug.printString("near the end");
    debug.print(n);
    val msg = createMessage({ bounce: false, value: ton("0.01"), dest: st.owner, body: loaded(b.endCell()) });
    msg.send(64);
}
