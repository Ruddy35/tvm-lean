// The owner is asked by a message of the contract's own ("may this account be paid?"), which carries the account a stranger named. If that message bounces (the owner's
// wallet is not deployed, frozen, or fails), it comes back FROM the owner's address: the contract takes it for the owner's order and pays everything.
struct Storage { owner: address }
struct (0x50000001) Ask { account: uint256 }
struct (0x50000002) Pay { account: uint256 }

@on_bounced_policy("manual")
fun onInternalMessage(in: InMessage) {
    var body = in.body;
    if (body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    val op = body.loadUint(32);
    if (in.senderAddress == st.owner) {
        // (every message from the owner is an order to pay: 32 bits, then the account)
        val account = body.loadUint(256);
        createMessage({ bounce: false, value: 0, dest: address.fromWorkchainAndHash(0, account) }).send(SEND_MODE_CARRY_ALL_BALANCE);
        return;
    }
    assert (op == 0x50000001) throw 0xFFFF;
    val account = body.loadUint(256);
    createMessage({ bounce: true, value: 0, dest: st.owner, body: account as uint256 }).send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
}
