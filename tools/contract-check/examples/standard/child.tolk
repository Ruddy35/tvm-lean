// Messages from contracts of its own: the account of a user has a code that is in a cell of codes the data refers to, and is
// deployed with an amount of 0, the user, this contract and its own code, in a `StateInit` written as FunC contracts do it
// (`store_dict`). `contract-check --standard` must name it: such a contract alone makes this one pay.
struct Storage {
    owner: address
    codes: cell
}

struct (0x20000001) Refund { queryId: uint64  amount: coins  user: address }
struct (0x20000002) SetOwner { owner: address }
type Msg = Refund | SetOwner

fun accountOf(code: cell, user: address): address {
    val data = beginCell().storeCoins(0).storeAddress(user).storeAddress(contract.getAddress()).storeRef(code).endCell();
    val init = beginCell().storeUint(0, 2).storeMaybeRef(code).storeMaybeRef(data).storeUint(0, 1).endCell();
    return address.fromWorkchainAndHash(0, init.hash());
}

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Refund => {
            var codes = st.codes.beginParse();
            assert (in.senderAddress == accountOf(codes.loadRef(), msg.user)) throw 74;
            val out = createMessage({ bounce: false, value: msg.amount, dest: msg.user });
            out.send(0);
        }
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 73;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        else => { throw 0xFFFF; }
    }
}
