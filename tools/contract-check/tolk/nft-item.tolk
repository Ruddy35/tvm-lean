// An NFT item (TEP-62) as written for Tolk 1.4: data of two forms, before and after the deployment by
// the collection. The index and the collection never change.
struct ItemStorage {
    itemIndex: uint64
    collection: address
    owner: address
    content: cell
}

struct ItemNotInitialized {
    itemIndex: uint64
    collection: address
}

struct (0x5fcc3d14) AskToChangeOwnership {
    queryId: uint64
    newOwner: address
    sendExcessesTo: address?
    customPayload: cell?
    forwardTonAmount: coins
    forwardPayload: RemainingBitsAndRefs
}

struct (0x05138d91) OwnershipAssigned {
    queryId: uint64
    oldOwner: address?
    payload: RemainingBitsAndRefs
}

struct (0x2fcb26a2) RequestStaticData { queryId: uint64 }
struct (0x8b771735) ResponseStaticData { queryId: uint64  itemIndex: uint256  collection: address }
struct (0xd53276db) ReturnExcessesBack { queryId: uint64 }
struct InitializeOnDeploy { owner: address  content: cell }

type Msg = AskToChangeOwnership | RequestStaticData

fun onInternalMessage(in: InMessage) {
    var ds = contract.getData().beginParse();
    val head = ds.loadAny<ItemNotInitialized>();
    if (ds.isEmpty()) {
        assert (in.senderAddress == head.collection) throw 405;
        val init = InitializeOnDeploy.fromSlice(in.body);
        contract.setData(ItemStorage {
            itemIndex: head.itemIndex, collection: head.collection, owner: init.owner, content: init.content,
        }.toCell());
        return;
    }
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        AskToChangeOwnership => {
            val owner = ds.loadAddress();
            val content = ds.loadRef();
            assert (in.senderAddress == owner) throw 401;
            contract.setData(ItemStorage {
                itemIndex: head.itemIndex, collection: head.collection, owner: msg.newOwner, content,
            }.toCell());
            if (msg.forwardTonAmount != 0) {
                val note = createMessage({
                    bounce: BounceMode.NoBounce,
                    value: msg.forwardTonAmount,
                    dest: msg.newOwner,
                    body: OwnershipAssigned { queryId: msg.queryId, oldOwner: owner, payload: msg.forwardPayload },
                });
                note.send(SEND_MODE_PAY_FEES_SEPARATELY);
            }
            if (msg.sendExcessesTo != null) {
                val excesses = createMessage({
                    bounce: BounceMode.NoBounce,
                    value: 0,
                    dest: msg.sendExcessesTo,
                    body: ReturnExcessesBack { queryId: msg.queryId },
                });
                excesses.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
            }
        }
        RequestStaticData => {
            val out = createMessage({
                bounce: BounceMode.NoBounce,
                value: 0,
                dest: in.senderAddress,
                body: ResponseStaticData {
                    queryId: msg.queryId, itemIndex: head.itemIndex as uint256, collection: head.collection,
                },
            });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => throw 0xFFFF
    }
}

get fun get_nft_index() { return ItemNotInitialized.fromCell(contract.getData()).itemIndex }
