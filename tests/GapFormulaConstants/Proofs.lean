import GapFormulaConstants.Article

namespace GapFormulaConstants.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,φ⟩
  exact Formula.equivSentence.symm_apply_apply φ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,f,t⟩
  rfl⟩

end GapFormulaConstants.Proofs
