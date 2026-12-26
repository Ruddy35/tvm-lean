// A place that only a more general state comes to. After the first fork the two paths have an amount each and the truth of a
// comparison of it: the engine proves them once, for any amount and any number, and there a small amount could be a large one,
// where an instruction stands that it has no rule for. `contract-check --standard` must not let go of the runs there: no run
// of the contract comes to it, and nobody sets a code.
struct Storage {
    owner: address
}

fun unknownToTheEngine(): slice asm "BLS_G1_ZERO"

fun onInternalMessage(in: InMessage) {
    var body = in.body;
    if (body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    val amount = body.loadCoins();
    val small = amount < 100;
    var value = body.loadCoins();
    if (value > 1000) { value = body.loadCoins(); }
    if (small) {
        if (amount >= 100) {
            assert (unknownToTheEngine().isEmpty()) throw 74;
            contract.setCodePostponed(in.body.preloadRef());
        }
    }
    assert (value != 7) throw 75;
    assert (in.senderAddress == st.owner) throw 73;
    val msg = createMessage({ bounce: false, value: value, dest: st.owner });
    msg.send(64);
}
