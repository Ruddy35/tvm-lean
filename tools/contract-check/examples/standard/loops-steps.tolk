// The code after a loop in a loop: it is come to from two forks of the outer loop's turn, and out of the inner loop, where
// fewer steps are left. What the engine proves there from the hypothesis of the outer loop, for any amount, is used at the
// third place with the hypothesis for the steps left there. `contract-check --standard` must follow all of it: only the owner
// sends. (Nothing else may change in the turn: then the three would not be states of one shape.)
struct Storage {
    owner: address
}

fun onInternalMessage(in: InMessage) {
    var body = in.body;
    if (body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    assert (in.senderAddress == st.owner) throw 73;
    var amount = body.loadCoins();
    while (amount > 3) {
        if (amount < 5) {
            amount -= 2;
        } else {
            if (amount < 9) {
                amount -= 3;
            } else {
                while (amount > 9) { amount -= 7; }
            }
        }
        amount -= 1;
    }
    val msg = createMessage({ bounce: false, value: amount, dest: st.owner });
    msg.send(64);
}
