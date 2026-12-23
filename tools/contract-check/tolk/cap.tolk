// A sale with a cap: an optional admin (address or none), amounts as coins, reserve and carry-all send.
// The cap never changes and what is raised never exceeds it.
struct Storage {
    admin: address?
    raised: coins
    cap: coins
}

fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x2a000001) Contribute {}
struct (0x2a000002) Collect { queryId: uint64 }
struct (0x2a000003) Renounce {}

type Msg = Contribute | Collect | Renounce

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Contribute => {
            var st = Storage.load();
            val total = st.raised + in.valueCoins;
            assert (total <= st.cap) throw 410;
            st.raised = total;
            st.save();
        }
        Collect => {
            val st = Storage.load();
            assert (st.admin != null && in.senderAddress == st.admin) throw 401;
            reserveGramsOnBalance(ton("0.05"), RESERVE_MODE_AT_MOST);
            val out = createMessage({
                bounce: BounceMode.NoBounce,
                value: 0,
                dest: st.admin,
                body: msg.queryId,
            });
            out.send(SEND_MODE_CARRY_ALL_BALANCE | SEND_MODE_IGNORE_ERRORS);
        }
        Renounce => {
            var st = Storage.load();
            assert (st.admin != null && in.senderAddress == st.admin) throw 401;
            st.admin = null;
            st.save();
        }
        else => throw 0xFFFF
    }
}

get fun raised() { return Storage.load().raised }
