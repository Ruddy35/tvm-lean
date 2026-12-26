// What a contract answers to whoever asks. `contract-check --standard` lists an operation as a harmless answer only if it is proved that by it the contract
// changes nothing, sends one message at most, back to whoever wrote, with no more TON than came; and the answer is no order by a standard as far as the tool
// saw. Ask and Thanks are; each of the others lacks one of these.
struct Storage {
    owner: address
    seen: uint32
    code: cell
}

struct (0x50000001) Ask { queryId: uint64  user: address }          // answered with a child's address
struct (0x50000002) Thanks { queryId: uint64 }                      // answered with TEP-74 `excesses`
struct (0x50000003) AskFor { queryId: uint64  to: address }         // answered to an address out of the message
struct (0x50000004) Remember { queryId: uint64 }                    // changes the data
struct (0x50000005) Twice { queryId: uint64 }                       // two answers
struct (0x50000006) Move { queryId: uint64  jettons: coins }        // answered with TEP-74 `transfer`: who wrote may be a token wallet
struct (0x50000007) SetOwner { owner: address }

type Msg = Ask | Thanks | AskFor | Remember | Twice | Move | SetOwner

fun childHash(code: cell, user: address): uint256 {
    val data = beginCell().storeAddress(contract.getAddress()).storeAddress(user).endCell();
    return beginCell().storeUint(0, 2).storeMaybeRef(code).storeMaybeRef(data).storeUint(0, 1).endCell().hash();
}

fun answer(to: address, body: cell, mode: int) {
    val out = createMessage({ bounce: false, value: 0, dest: to, body: body });
    out.send(mode);
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    match (msg) {
        Ask => {
            val body = beginCell().storeUint(0x50000011, 32).storeUint(msg.queryId, 64).storeUint(4, 3).storeInt(BASECHAIN, 8).storeUint(childHash(st.code, msg.user), 256).endCell();
            answer(in.senderAddress, body, SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        Thanks => {
            answer(in.senderAddress, beginCell().storeUint(0xd53276db, 32).storeUint(msg.queryId, 64).endCell(), SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        AskFor => {
            answer(msg.to, beginCell().storeUint(0x50000013, 32).storeUint(msg.queryId, 64).endCell(), SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        Remember => {
            st.seen += 1;
            contract.setData(st.toCell());
            answer(in.senderAddress, beginCell().storeUint(0x50000014, 32).storeUint(msg.queryId, 64).endCell(), SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        Twice => {
            val body = beginCell().storeUint(0x50000015, 32).storeUint(msg.queryId, 64).endCell();
            answer(in.senderAddress, body, SEND_MODE_REGULAR);
            answer(in.senderAddress, body, SEND_MODE_REGULAR);
        }
        Move => {
            val body = beginCell().storeUint(0x0f8a7ea5, 32).storeUint(msg.queryId, 64).storeCoins(msg.jettons).storeAddress(in.senderAddress).storeAddress(in.senderAddress)
                .storeUint(0, 1).storeCoins(0).storeUint(0, 1).endCell();
            answer(in.senderAddress, body, SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 401;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

get fun owner() { return Storage.fromCell(contract.getData()).owner }
