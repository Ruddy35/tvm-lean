// Who is in a list of the data, as wallets keep their extensions and plugins, by each way there is to ask for the sender: the account's number, in the
// contract's own workchain (0x42000001), the workchain and the number (0x42000002), the address as it is (0x42000003). Two of the lists
// are in cells of their own. Only the owner adds to a list (0x42000004).
struct Both { list: dict }
struct Addresses { list: map<address, bool> }
struct Storage { owner: address, both: Cell<Both>, addresses: Cell<Addresses>, accounts: dict }

struct (0x42000001) ByAccount { amount: coins }
struct (0x42000002) ByBoth { code: cell }
struct (0x42000003) ByAddress { amount: coins }
struct (0x42000004) Add { account: uint256 }
type Message = ByAccount | ByBoth | ByAddress | Add

fun dict.hasNumber(self, len: int, key: int): bool asm(key self len) "DICTUGET" "NULLSWAPIFNOT" "NIP"
fun dict.hasBits(self, len: int, key: slice): bool asm(key self len) "DICTGET" "NULLSWAPIFNOT" "NIP"
fun dict.setNumber(mutate self, len: int, key: int, value: slice): void asm(value key self len) "DICTUSET"

fun pay(to: address, amount: coins) {
    createMessage({ bounce: false, value: amount, dest: to }).send(1);
}

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Message.fromSlice(in.body);
    match (msg) {
        ByAccount => {
            val (wc, account) = in.senderAddress.getWorkchainAndHash();
            val (mine, _) = contract.getAddress().getWorkchainAndHash();
            assert (wc == mine) throw 71;
            assert (st.accounts.hasNumber(256, account)) throw 72;
            pay(in.senderAddress, msg.amount);
        }
        ByBoth => {
            val (wc, account) = in.senderAddress.getWorkchainAndHash();
            val key = beginCell().storeInt(wc, 8).storeUint(account, 256).endCell().beginParse();
            assert (st.both.load().list.hasBits(264, key)) throw 72;
            contract.setCodePostponed(msg.code);
        }
        ByAddress => {
            assert (st.addresses.load().list.exists(in.senderAddress)) throw 72;
            pay(in.senderAddress, msg.amount);
        }
        Add => {
            assert (in.senderAddress == st.owner) throw 73;
            st.accounts.setNumber(256, msg.account, beginCell().storeBool(true).endCell().beginParse());
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}
