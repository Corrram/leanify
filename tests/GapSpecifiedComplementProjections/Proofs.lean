import GapSpecifiedComplementProjections.Article

namespace GapSpecifiedComplementProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ U W h
  simp [h, Submodule.ker_projectionOnto]⟩

end GapSpecifiedComplementProjections.Proofs
