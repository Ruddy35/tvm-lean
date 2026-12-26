// `try` as the compiler writes it: the registers saved by SETCONTCTRMANY, a function called by PREPAREDICT and CALLXARGS with
// a number of results; behind it the globals are what they were. `contract-check --standard` must follow the run whether the
// cell is readable or not, and know the sender behind the `try`: only the owner sends.
struct Storage { owner: address }
global kept: int
global asked: int

@noinline
fun readable(c: cell): bool {
    try {
        var s = c.beginParse();
        return s.loadUint(8) > 0;
    } catch {
        return false;
    }
}

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    kept = 5;
    asked = in.body.preloadUint(8);
    val st = Storage.fromCell(contract.getData());
    if (!readable(in.body.preloadRef())) { asked = 0; }
    assert (in.senderAddress == st.owner) throw 73;
    val msg = createMessage({ bounce: false, value: kept + asked, dest: st.owner });
    msg.send(64);
}
