// The counter is beside the signed part, not in it: the message works twice, the second time with the next counter, which anybody can write there.
import "@stdlib/gas-payments"
struct Storage { seqno: uint32  key: uint256 }
struct Order { validUntil: uint32  amount: coins  dest: address }

fun onInternalMessage(in: InMessage) {}

fun onExternalMessage(inMsg: slice) {
    val signature = inMsg.loadBits(512);
    val seqno = inMsg.loadUint(32);
    val signed = inMsg.loadRef();
    var st = Storage.fromCell(contract.getData());
    val order = Order.fromCell(signed);
    assert (blockchain.now() < order.validUntil) throw 35;
    assert (seqno == st.seqno) throw 33;
    assert (isSignatureValid(signed.hash(), signature, st.key)) throw 36;
    acceptExternalMessage();
    st.seqno += 1;
    contract.setData(st.toCell());
    createMessage({ bounce: false, value: order.amount, dest: order.dest }).send(SEND_MODE_IGNORE_ERRORS);
}
