import TvmLean.Proofs.Pipe.Rule

/-!
# From the definitions `contract-check` proves to the meaning of the rules

The module the pipeline writes beside a checked one (tools/pipeline/emit.py) has every rule as data and shows that what was
proved implies its meaning, `Rule.Holds`; here is what those theorems use.
-/

namespace TvmLean.Pipe

/-- What a rule of every committed run implies is a rule of every committed run, of a code that installs none. -/
theorem keepsRule_mono {C : Cell} {P : Option Cell → Prop} {R R' : Tx.Env → Cell → Cell → Cell → Prop}
    (h : Tx.KeepsRule C P (fun _ _ => False) R)
    (hr : ∀ e old new acts, (¬∃ c, Tx.Installs acts c) → R e old new acts → R' e old new acts) : Tx.KeepsRule C P (fun _ _ => False) R' :=
  fun e data c4 c5 hw hd hrun =>
    let ⟨h1, h2, h3⟩ := h e data c4 c5 hw hd hrun
    ⟨h1, h2, hr _ _ _ _ (fun ⟨c, hc⟩ => h2 c hc) h3⟩

end TvmLean.Pipe
