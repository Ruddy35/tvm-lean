-- The books of pool.tolk: two reserves and a supply of shares. Whose word it is that something came: the router's, the address the data start with.
-- contract-check: invariant Inv
-- contract-check: rule Books.Kept token0
-- contract-check: rule Books.Kept token1
-- contract-check: rule Books.Owed shares
-- contract-check: rule Books.Share [[reserve0], [reserve1]] [supply] []
-- contract-check: rule Books.Fair 0x20000002 [([reserve0], token0.comes), ([reserve1], token1.comes)] [supply] shares.goes
import TvmLean.Proofs.Books.Close

open TvmLean.Tx

/-- Any data that are an ordinary cell (no library, no proof in its place). -/
def Inv (data : Option Cell) : Prop := ∃ d, data = some d ∧ d.special = false

/-! The data: the router, the two reserves, the supply. -/
def reserve0 : Place := ⟨[.bits 267], .coins⟩
def reserve1 : Place := ⟨[.bits 267, .coins], .coins⟩
def supply : Place := ⟨[.bits 267, .coins, .coins], .coins⟩
def router : Who := .sender ⟨[], .bits 267⟩

/-! The messages: `Swap` (the side, the amount), `Provide` (both amounts), `Burn` (the shares) come; `Pay` (both amounts) and `Mint` (the shares) go. -/
def side : Place := ⟨[.bits 32], .bits 1⟩
def swapped : Place := ⟨[.bits 33], .coins⟩
def first : Place := ⟨[.bits 32], .coins⟩
def second : Place := ⟨[.bits 32, .coins], .coins⟩

def token0 : Books.Account where
  held := [reserve0]
  who := [router]
  comes := [⟨0x20000001, swapped, some (side, 0)⟩, ⟨0x20000002, first, none⟩]
  goes := { says := [⟨0x20000011, first, none⟩], silent := [0x20000012] }

def token1 : Books.Account where
  held := [reserve1]
  who := [router]
  comes := [⟨0x20000001, swapped, some (side, 1)⟩, ⟨0x20000002, second, none⟩]
  goes := { says := [⟨0x20000011, second, none⟩], silent := [0x20000012] }

/-- The supply is what the pool owes: `Mint` promises shares, `Burn` gives them back. -/
def shares : Books.Account where
  held := [supply]
  who := [router]
  comes := [⟨0x20000003, first, none⟩]
  goes := { says := [⟨0x20000012, first, none⟩], silent := [0x20000011] }
