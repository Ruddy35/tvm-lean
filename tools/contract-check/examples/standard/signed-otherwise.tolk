// Nothing comes from outside the network; an order signed with a P256 key is brought in the message of whoever has it, and nothing keeps it from being brought again. The signature is checked by an
// instruction of which the tool does not see what it signs: the page may not say that no signed message works twice.
import "@stdlib/gas-payments"

struct Storage {
    owner: address
    key: bits264
    price: coins
}

struct (0x30000001) SetKey { key: bits264 }
struct (0x30000002) Signed { signature: bits512  rest: RemainingBitsAndRefs }

type Msg = SetKey | Signed

fun isP256Valid(hash: uint256, signature: slice, key: slice): bool
    asm "P256_CHKSIGNU"

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    match (msg) {
        SetKey => {
            assert (in.senderAddress == st.owner) throw 401;
            st.key = msg.key;
            contract.setData(st.toCell());
        }
        Signed => {
            assert (isP256Valid(msg.rest.hash(), msg.signature as slice, st.key as slice)) throw 36;
            var rest = msg.rest;
            st.price = rest.loadCoins();
            contract.setData(st.toCell());
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}
