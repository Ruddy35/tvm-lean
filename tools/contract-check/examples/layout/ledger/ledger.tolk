// Data over several cells: the configuration and the totals in cells of their own, one of them with a
// cell inside.
struct Limits { maxDeposit: coins }
struct Config { feeBps: uint16  limits: Cell<Limits> }
struct Totals { supply: coins  count: uint64 }
struct Storage {
    owner: address
    config: Cell<Config>
    totals: Cell<Totals>
}
fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x00000001) SetFee { feeBps: uint16 }
struct (0x00000002) SetLimit { maxDeposit: coins }
struct (0x00000003) Deposit { }
type Msg = SetFee | SetLimit | Deposit

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        SetFee => {
            var st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            assert (msg.feeBps <= 1000) throw 402;
            var config = st.config.load();
            config.feeBps = msg.feeBps;
            st.config = config.toCell();
            st.save();
        }
        SetLimit => {
            var st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            var config = st.config.load();
            var limits = config.limits.load();
            limits.maxDeposit = msg.maxDeposit;
            config.limits = limits.toCell();
            st.config = config.toCell();
            st.save();
        }
        Deposit => {
            var st = Storage.load();
            val config = st.config.load();
            assert (in.valueCoins <= config.limits.load().maxDeposit) throw 403;
            var totals = st.totals.load();
            totals.supply += in.valueCoins;
            totals.count += 1;
            st.totals = totals.toCell();
            st.save();
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}
get fun fee() { return Storage.load().config.load().feeBps }
