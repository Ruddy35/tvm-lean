import Lean.Meta.Tactic.Simp.RegisterCommand

/-! The simp set of `check_standard` (TvmLean/Proofs/Check/Standard.lean): built once, not at each of its many uses (a list of
forty lemmas after `simp only` is put together anew by every call, a fifth of a second). -/

/-- What writes a rule of TvmLean/Proofs/Tx/Standard.lean out. -/
register_simp_attr standard_rule
