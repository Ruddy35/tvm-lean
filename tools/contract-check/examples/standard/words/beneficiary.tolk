// Only the owner makes it pay, and he says nothing of whom: the account is a number of the data that anybody can set.
struct Storage { owner: address  winner: uint256 }
struct (0x51000001) Claim { account: uint256 }
struct (0x51000002) Close {}
type Msg = Claim | Close

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Claim => { st.winner = msg.account; contract.setData(st.toCell()); }
        Close => {
            assert (in.senderAddress == st.owner) throw 73;
            createMessage({ bounce: false, value: 0, dest: address.fromWorkchainAndHash(0, st.winner) }).send(SEND_MODE_CARRY_ALL_BALANCE);
        }
        else => throw 0xFFFF
    }
}
