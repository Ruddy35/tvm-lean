// A loop that puts a message together from an amount: at its head the amount is only in the builder, on which every turn
// writes. The amounts come from two places of the message, and the turns are counted from it in two ways: the engine meets
// the states of the loop for any amount. `contract-check --standard` must follow all of it: only the owner sends.
struct Storage {
    owner: address
}

fun onInternalMessage(in: InMessage) {
    var body = in.body;
    if (body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    assert (in.senderAddress == st.owner) throw 73;
    var amount = body.loadCoins();
    if (amount > 1000) { amount = body.loadCoins(); }
    var turns = amount + 1;
    if (amount > 2000) { turns = amount + 2; }
    var out = beginCell().storeCoins(amount);
    if (turns > 5000) { turns -= 1000; }
    while (turns > 100) {
        turns -= 100;
        out.storeUint(5, 3);
    }
    val msg = createMessage({ bounce: false, value: ton("0.01"), dest: st.owner, body: out.endCell() });
    msg.send(64);
}
