import TvmLean.Proofs.Layout.Field

/-!
# What a transaction changes in the layout of the data

The vocabulary of TvmLean/Proofs/Layout/Field.lean speaks of one cell. A rule on a transaction relates the data
before it and the data it commits, two cells: `Changes old new fs gs` says that the fields `fs` at the start of `old` are
`gs` in `new` and that everything after them is the same, so "only the seqno changes, by one" is
`∃ n, Layout.Changes old new [.uint 32 n] [.uint 32 (n + 1)]`: the fields after the seqno need no name. A field that
is named in both lists stays as it is.
-/

namespace TvmLean.Layout

/-- **Only these fields change**: `old` starts with the fields `fs` and `new` with `gs`, both are ordinary, and what
follows, bits and references, is the same in both. -/
def Changes (old new : Cell) (fs gs : List Field) : Prop :=
  old.special = false ∧ new.special = false ∧ OkAll fs ∧ OkAll gs ∧
    ∃ (rest : BitString) (restRefs : Array Cell), old.bits = bitsOf fs ++ rest ∧ old.refs = refsOf fs ++ restRefs ∧
      new.bits = bitsOf gs ++ rest ∧ new.refs = refsOf gs ++ restRefs

theorem Changes.before {old new : Cell} {fs gs : List Field} (h : Changes old new fs gs) : At old fs :=
  let ⟨h1, _, h3, _, r, s, h5, h6, _⟩ := h
  ⟨h1, h3, r, s, h5, h6⟩

theorem Changes.after {old new : Cell} {fs gs : List Field} (h : Changes old new fs gs) : At new gs :=
  let ⟨_, h2, _, h4, r, s, _, _, h7, h8⟩ := h
  ⟨h2, h4, r, s, h7, h8⟩

/-- The amount at the start of a slice, as `LDGRAMS` reads it: its length in bytes in 4 bits, then its bytes. -/
def coins (s : Slice) : Nat := bitsToNat ((s.advanceBits 4).readBits (bitsToNat (s.readBits 4) * 8))

end TvmLean.Layout
