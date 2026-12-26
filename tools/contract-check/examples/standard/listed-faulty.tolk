// listed.tolk with each check broken: 0x42000001 looks for the number the message brings, not for the sender's; 0x42000002 does not look at what it found;
// 0x42000004 lets anybody add to the list, and who is in it may send (0x42000003, by the account in any workchain): that is no protection.
struct Both { list: dict }
struct Addresses { list: map<address, bool> }
struct Storage { owner: address, both: Cell<Both>, addresses: Cell<Addresses>, accounts: dict }

struct (0x42000001) ByAccount { amount: coins, account: uint256 }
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
            assert (st.accounts.hasNumber(256, msg.account)) throw 72;
            assert (account != 0) throw 74;
            pay(in.senderAddress, msg.amount);
        }
        ByBoth => {
            val (wc, account) = in.senderAddress.getWorkchainAndHash();
            val key = beginCell().storeInt(wc, 8).storeUint(account, 256).endCell().beginParse();
            if (!st.both.load().list.hasBits(264, key)) { debug.printString("not in the list"); }
            contract.setCodePostponed(msg.code);
        }
        ByAddress => {
            val (_, account) = in.senderAddress.getWorkchainAndHash();
            assert (st.accounts.hasNumber(256, account)) throw 72;
            pay(in.senderAddress, msg.amount);
        }
        Add => {
            st.accounts.setNumber(256, msg.account, beginCell().storeBool(true).endCell().beginParse());
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}
