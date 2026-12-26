// The operation is beside the signed part: what the owner signed as a payment works as an order to change the key, or to install a code, for whoever sends it so.
import "@stdlib/gas-payments"
struct Storage { seqno: uint32  key: uint256 }

fun onInternalMessage(in: InMessage) {}

fun onExternalMessage(inMsg: slice) {
    val signature = inMsg.loadBits(512);
    val op = inMsg.loadUint(32);
    val seqno = inMsg.loadUint(32);
    val signed = inMsg.loadRef();
    var st = Storage.fromCell(contract.getData());
    var order = signed.beginParse();
    assert (seqno == st.seqno) throw 33;
    assert (order.loadUint(32) == seqno) throw 33;
    assert (isSignatureValid(signed.hash(), signature, st.key)) throw 36;
    acceptExternalMessage();
    st.seqno += 1;
    if (op == 1) { st.key = inMsg.loadUint(256); }
    if (op == 2) { contract.setCodePostponed(inMsg.loadRef()); }
    contract.setData(st.toCell());
    if (op == 0) {
        val amount = order.loadCoins();
        createMessage({ bounce: false, value: amount, dest: order.loadAddress() }).send(SEND_MODE_IGNORE_ERRORS);
    }
}
