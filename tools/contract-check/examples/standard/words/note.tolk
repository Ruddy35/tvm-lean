// A contract that holds tokens. Anybody may leave a note in it; whoever asks gets the note, also a token wallet that tells of tokens that came. The note is what a stranger
// wrote: `transfer`, to himself. The contract's own token wallet gets it from its owner.
struct Storage { a: uint256  b: uint256  owner: address }
struct (0x53000001) Leave { a: uint256  b: uint256 }
struct (0x7362d09c) Notice { queryId: uint64 }
struct Note { a: uint256  b: uint256 }
type Msg = Leave | Notice

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Leave => { st.a = msg.a; st.b = msg.b; contract.setData(st.toCell()); }
        Notice => {
            createMessage({ bounce: false, value: 0, dest: in.senderAddress, body: Note { a: st.a, b: st.b } }).send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => throw 0xFFFF
    }
}
