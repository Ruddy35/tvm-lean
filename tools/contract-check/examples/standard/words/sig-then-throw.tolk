// Nothing comes from outside the network. The order goes on only with a good signature, by a pay-out the owner's contract is not asked about: brought again it is paid again.
struct Storage { owner: address  key: uint256 }
struct (0x58000001) Pay { signature: bits512  signed: RemainingBitsAndRefs }
struct (0x58000002) SetKey { key: uint256 }
type Msg = Pay | SetKey

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Pay => {
            assert (isSignatureValid(msg.signed.hash(), msg.signature as slice, st.key)) throw 74;
            var order = msg.signed;
            val amount = order.loadCoins();
            createMessage({ bounce: false, value: amount, dest: order.loadAddress() }).send(SEND_MODE_REGULAR);
        }
        SetKey => {
            assert (in.senderAddress == st.owner) throw 73;
            st.key = msg.key;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}
