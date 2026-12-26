// A contract that obeys its own children (the accounts and the pools of an exchange): it works out the address of a child from a code in its data and from
// data it puts together, and asks whether the sender is that one. `contract-check --standard` must name each child by its code, say which of its data are
// free and whether they name this contract. It must not take for a child of a known code: an address out of the message for the sender (Unchecked), a contract whose
// code the message brings (FromAnyCode), an address that is the hash of something else than a `StateInit` (FromHash); nor say of one whose data name somebody
// else that they name this contract (FromOther).
struct Storage {
    owner: address
    codes: cell   // of its references: 0 a pool, 1 an account, 2 what a pool deploys
}

struct (0x40000001) FromAccount { jettons: coins  user: address  wallet: address }
struct (0x40000002) FromPool { jettons: coins  user: address  wallet0: address  wallet1: address }
struct (0x40000003) FromStray { jettons: coins  user: address }
struct (0x40000004) Unchecked { jettons: coins  user: address  claimed: address }
struct (0x40000005) SetCodes { codes: cell }
struct (0x40000006) FromTwin { jettons: coins  user: address }
struct (0x40000007) FromAnyCode { jettons: coins  user: address  code: cell }
struct (0x40000008) FromOther { jettons: coins  user: address }
struct (0x40000009) FromHash { jettons: coins  user: address }
struct (0x4000000a) FromFixed { jettons: coins  user: address }

type Msg = FromAccount | FromPool | FromStray | Unchecked | SetCodes | FromTwin | FromAnyCode | FromOther | FromHash | FromFixed

@inline
fun at(hash: uint256): slice {
    return beginCell().storeUint(4, 3).storeInt(BASECHAIN, 8).storeUint(hash, 256).endCell().beginParse();
}

@inline
fun child(code: cell, data: cell): slice {
    return at(beginCell().storeUint(0, 2).storeMaybeRef(code).storeMaybeRef(data).storeUint(0, 1).endCell().hash());
}

fun codesOf(codes: cell): (cell, cell, cell) {
    var s = codes.beginParse();
    val pool = s.loadRef();
    val account = s.loadRef();
    return (pool, account, s.loadRef());
}

// a code that is a constant of this one
fun fixedCode(): cell
    asm "<b x{D1} s, <b x{D2} s, b> ref, b> PUSHREF"

fun pay(jettons: coins, user: address, wallet: address) {
    // TEP-74 `transfer`
    val body = beginCell().storeUint(0x0f8a7ea5, 32).storeUint(0, 64).storeCoins(jettons).storeAddress(user).storeAddress(user).storeUint(0, 1).storeCoins(0).storeUint(0, 1).endCell();
    val out = createMessage({ bounce: true, value: 0, dest: wallet, body: body });
    out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    val sender = in.senderAddress as slice;
    val (poolCode, accountCode, deployedCode) = codesOf(st.codes);
    match (msg) {
        FromAccount => {
            // [this contract, the user, the wallet, a balance of 0]
            val data = beginCell().storeAddress(contract.getAddress()).storeAddress(msg.user).storeAddress(msg.wallet).storeCoins(0).endCell();
            assert (sender.bitsEqual(child(accountCode, data))) throw 82;
            pay(msg.jettons, msg.user, msg.wallet);
        }
        FromPool => {
            // [a flag and a fee, a reference to [this contract, two wallets, a code]]
            val inner = beginCell().storeAddress(contract.getAddress()).storeAddress(msg.wallet0).storeAddress(msg.wallet1).storeRef(deployedCode).endCell();
            val data = beginCell().storeUint(0, 1).storeUint(20, 8).storeRef(inner).endCell();
            assert (sender.bitsEqual(child(poolCode, data))) throw 83;
            pay(msg.jettons, msg.user, msg.wallet0);
        }
        FromStray => {
            // [the user, a balance of 0]: whose child it is the data do not say
            val data = beginCell().storeAddress(msg.user).storeCoins(0).endCell();
            assert (sender.bitsEqual(child(accountCode, data))) throw 84;
            pay(msg.jettons, msg.user, msg.user);
        }
        Unchecked => {
            // the fault: the address of the child is compared with one out of the message
            val data = beginCell().storeAddress(contract.getAddress()).storeAddress(msg.user).storeAddress(msg.user).storeCoins(0).endCell();
            assert ((msg.claimed as slice).bitsEqual(child(accountCode, data))) throw 85;
            pay(msg.jettons, msg.user, msg.user);
        }
        SetCodes => {
            assert (in.senderAddress == st.owner) throw 401;
            st.codes = msg.codes;
            contract.setData(st.toCell());
        }
        FromTwin => {
            // another contract of this very code, as the wallets of a jetton: [a balance of 0, the user, the same owner, the same codes]
            val data = beginCell().storeCoins(0).storeAddress(msg.user).storeAddress(st.owner).storeRef(st.codes).endCell();
            assert (sender.bitsEqual(child(contract.getCode(), data))) throw 86;
            pay(msg.jettons, msg.user, msg.user);
        }
        FromAnyCode => {
            // the data are these, but the code is the sender's own
            val data = beginCell().storeAddress(contract.getAddress()).storeAddress(msg.user).endCell();
            assert (sender.bitsEqual(child(msg.code, data))) throw 87;
            pay(msg.jettons, msg.user, msg.user);
        }
        FromOther => {
            // [the owner, the user]: a child of the owner's, not of this contract
            val data = beginCell().storeAddress(st.owner).storeAddress(msg.user).endCell();
            assert (sender.bitsEqual(child(accountCode, data))) throw 88;
            pay(msg.jettons, msg.user, msg.user);
        }
        FromHash => {
            // the hash of the data alone, with no code
            val data = beginCell().storeAddress(contract.getAddress()).storeAddress(msg.user).endCell();
            assert (sender.bitsEqual(at(data.hash()))) throw 89;
            pay(msg.jettons, msg.user, msg.user);
        }
        FromFixed => {
            val data = beginCell().storeAddress(contract.getAddress()).storeAddress(msg.user).endCell();
            assert (sender.bitsEqual(child(fixedCode(), data))) throw 90;
            pay(msg.jettons, msg.user, msg.user);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

get fun owner() { return Storage.fromCell(contract.getData()).owner }
