import GapSparseSplicing.Article

namespace GapSparseSplicing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨I, Y, z, S, f, g⟩
  apply congrArg (fun u => (⟨I, Y, z, u⟩ : SparseSwitchValue))
  apply DFinsupp.ext
  intro i
  by_cases h : i ∈ S <;> simp [DFinsupp.piecewise_apply, h]⟩

end GapSparseSplicing.Proofs
