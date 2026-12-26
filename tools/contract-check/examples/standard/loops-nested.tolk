// A loop in a loop: the code after the inner one is come to from two forks of the outer loop's turn, and out of the inner
// loop, where fewer steps are left. What the engine proves there from the hypothesis of the outer loop must be of use at all
// three; what only the way through the inner loop changes (a cell where there was none, a count) belongs to the family of the
// outer one's states. `contract-check --standard` must follow all of it: only the owner sends.
struct Storage {
    owner: address
}

fun noCell(): cell? asm "PUSHNULL"

fun onInternalMessage(in: InMessage) {
    var body = in.body;
    if (body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    assert (in.senderAddress == st.owner) throw 73;
    var amount = body.loadCoins();
    var note = noCell();
    var times = 0;
    while (amount > 3) {
        if (amount < 5) {
            amount -= 2;
        } else {
            if (amount < 9) {
                amount -= 3;
            } else {
                while (amount > 9) { amount -= 7; }
                note = beginCell().storeCoins(amount).storeMaybeRef(note).endCell();
                times += 1;
            }
        }
        amount -= 1;
    }
    val msg = createMessage({ bounce: false, value: amount, dest: st.owner, body: beginCell().storeMaybeRef(note).storeUint(times, 32).endCell() });
    msg.send(64);
}
