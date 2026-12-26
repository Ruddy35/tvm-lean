// The signature covers the cell in the reference (counter, time limit, amount), not the address beside it: whoever sees the owner's message puts his own address there.
import "@stdlib/gas-payments"
struct Storage { seqno: uint32  key: uint256 }
struct Order { seqno: uint32  validUntil: uint32  amount: coins }

fun onInternalMessage(in: InMessage) {}

fun onExternalMessage(inMsg: slice) {
    val signature = inMsg.loadBits(512);
    val seqno = inMsg.loadUint(32);
    val dest = inMsg.loadAddress();
    val signed = inMsg.loadRef();
    var st = Storage.fromCell(contract.getData());
    val order = Order.fromCell(signed);
    assert (blockchain.now() < order.validUntil) throw 35;
    assert (seqno == st.seqno) throw 33;
    assert (order.seqno == seqno) throw 33;
    assert (isSignatureValid(signed.hash(), signature, st.key)) throw 36;
    acceptExternalMessage();
    st.seqno += 1;
    contract.setData(st.toCell());
    createMessage({ bounce: false, value: order.amount, dest: dest }).send(SEND_MODE_IGNORE_ERRORS);
}
