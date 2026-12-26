// Deposits by sender: a map with address keys and coins in the data, the withdrawal bounced back into
// it. The fee address never changes.
struct Storage {
    feeTo: address
    balances: map<address, coins>
}

fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x3c000001) Deposit {}
struct (0x3c000002) Withdraw { amount: coins }
struct (0x3c000003) Payout { amount: coins }

type Msg = Deposit | Withdraw

fun onBouncedMessage(in: InMessageBounced) {
    in.bouncedBody.skipBouncedPrefix();
    val back = Payout.fromSlice(in.bouncedBody);
    var st = Storage.load();
    val had = st.balances.get(in.senderAddress);
    st.balances.set(in.senderAddress, (had.isFound ? had.loadValue() : 0 as coins) + back.amount);
    st.save();
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Deposit => {
            var st = Storage.load();
            val had = st.balances.get(in.senderAddress);
            st.balances.set(in.senderAddress, (had.isFound ? had.loadValue() : 0 as coins) + in.valueCoins);
            st.save();
        }
        Withdraw => {
            var st = Storage.load();
            val had = st.balances.mustGet(in.senderAddress, 404);
            assert (msg.amount <= had) throw 405;
            st.balances.set(in.senderAddress, had - msg.amount);
            st.save();
            val out = createMessage({
                bounce: BounceMode.Only256BitsOfBody,
                value: msg.amount,
                dest: in.senderAddress,
                body: Payout { amount: msg.amount },
            });
            out.send(SEND_MODE_REGULAR);
        }
        else => throw 0xFFFF
    }
}

get fun balanceOf(who: address): coins {
    val r = Storage.load().balances.get(who);
    return r.isFound ? r.loadValue() : 0 as coins;
}
