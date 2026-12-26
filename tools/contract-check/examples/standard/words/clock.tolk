// The clock pays the winner everything, and anybody can name himself the winner.
struct Storage { owner: address  winner: uint256 }
struct (0x51000001) Claim { account: uint256 }
fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = Claim.fromSlice(in.body);
    st.winner = msg.account;
    contract.setData(st.toCell());
}
fun onRunTickTock(isTock: bool) {
    val st = Storage.fromCell(contract.getData());
    createMessage({ bounce: false, value: 0, dest: address.fromWorkchainAndHash(0, st.winner) }).send(SEND_MODE_CARRY_ALL_BALANCE);
}
