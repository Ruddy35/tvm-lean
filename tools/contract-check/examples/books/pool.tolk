// A small product pool: two reserves, a supply of shares, a fee of 0.3 %. It holds no tokens itself: the router (whose address it keeps) tells
// it what came, and it tells the router what to pay. A teaching contract for the accounting templates (books): pool-*.tolk are the same with one mistake each.
struct Storage {
    router: address
    reserve0: coins
    reserve1: coins
    supply: coins
}

// from the router: so much of the token `side` came, for a swap; so much of both, for shares; so many shares were burnt
struct (0x20000001) Swap { side: bool  amount: coins  minOut: coins  to: address }
struct (0x20000002) Provide { amount0: coins  amount1: coins  to: address }
struct (0x20000003) Burn { shares: coins  to: address }
type Msg = Swap | Provide | Burn

// to the router: pay so much of both; give so many shares
struct (0x20000011) Pay { out0: coins  out1: coins  to: address }
struct (0x20000012) Mint { shares: coins  to: address }

fun swapped(amount: int, reserveIn: int, reserveOut: int): int {
    val put = amount * 997;
    return mulDivFloor(put, reserveOut, reserveIn * 1000 + put);
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    assert (in.senderAddress == st.router) throw 401;
    match (msg) {
        Swap => {
            assert (msg.amount > 0) throw 402;
            var out0 = 0;
            var out1 = 0;
            if (msg.side) {
                out0 = swapped(msg.amount, st.reserve1, st.reserve0);
                assert (out0 >= msg.minOut) throw 403;
                st.reserve1 += msg.amount;
                st.reserve0 -= out0;
            } else {
                out1 = swapped(msg.amount, st.reserve0, st.reserve1);
                assert (out1 >= msg.minOut) throw 403;
                st.reserve0 += msg.amount;
                st.reserve1 -= out1;
            }
            contract.setData(st.toCell());
            val m = createMessage({ bounce: false, value: 0, dest: st.router, body: Pay { out0, out1, to: msg.to } });
            m.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        Provide => {
            var shares: int = msg.amount0;
            if (st.supply > 0) {
                shares = min(mulDivFloor(msg.amount0, st.supply, st.reserve0), mulDivFloor(msg.amount1, st.supply, st.reserve1));
            }
            assert (shares > 0) throw 404;
            st.reserve0 += msg.amount0;
            st.reserve1 += msg.amount1;
            st.supply += shares;
            contract.setData(st.toCell());
            val m = createMessage({ bounce: false, value: 0, dest: st.router, body: Mint { shares, to: msg.to } });
            m.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        Burn => {
            assert (msg.shares <= st.supply) throw 405;
            val out0 = mulDivFloor(msg.shares, st.reserve0, st.supply);
            val out1 = mulDivFloor(msg.shares, st.reserve1, st.supply);
            st.reserve0 -= out0;
            st.reserve1 -= out1;
            st.supply -= msg.shares;
            contract.setData(st.toCell());
            val m = createMessage({ bounce: false, value: 0, dest: st.router, body: Pay { out0, out1, to: msg.to } });
            m.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

get fun reserves() {
    val st = Storage.fromCell(contract.getData());
    return (st.reserve0, st.reserve1, st.supply);
}
