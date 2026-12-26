// Orders are signed. Whoever brings one himself needs the counter; the relay named in the data (which carries anybody's orders) does not: there the same signed order works
// again and again.
struct Storage { seqno: uint32  relay: address  key: uint256  paid: uint32 }
struct (0x5b000001) Own { signature: bits512  signed: RemainingBitsAndRefs }
struct (0x5b000002) Relayed { signature: bits512  signed: RemainingBitsAndRefs }
struct (0x5b000003) Clear {}
type Msg = Own | Relayed | Clear

fun pay(order: slice) {
    val amount = order.loadCoins();
    createMessage({ bounce: false, value: amount, dest: order.loadAddress() }).send(SEND_MODE_REGULAR);
}

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Own => {
            var order = msg.signed;
            assert (isSignatureValid(order.hash(), msg.signature as slice, st.key)) throw 74;
            assert (order.loadUint(32) == st.seqno) throw 33;
            st.seqno += 1;
            contract.setData(st.toCell());
            pay(order);
        }
        Relayed => {
            assert (in.senderAddress == st.relay) throw 73;
            assert (isSignatureValid(msg.signed.hash(), msg.signature as slice, st.key)) throw 74;
            var order = msg.signed;
            order.skipBits(32);
            pay(order);
        }
        Clear => {
            assert (in.senderAddress == st.relay) throw 73;
            st.paid = 0;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}
