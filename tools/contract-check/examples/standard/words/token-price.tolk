// It buys tokens: whatever its token wallet writes, it pays the one named there for the tokens that came. The wallet writes whenever anybody sends the contract a token: of
// which operation it is the contract does not ask. The price is one TON a token whatever the token's worth.
struct Storage { wallet: address  owner: address }
struct (0x5c000001) SetWallet { wallet: address }

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    var body = in.body;
    if (in.senderAddress == st.wallet) {
        body.skipBits(96);
        val amount = body.loadCoins();
        val from = body.loadAddress();
        createMessage({ bounce: false, value: amount * 1000000000, dest: from }).send(SEND_MODE_REGULAR);
        return;
    }
    val msg = SetWallet.fromSlice(body);
    assert (in.senderAddress == st.owner) throw 73;
    st.wallet = msg.wallet;
    contract.setData(st.toCell());
}
