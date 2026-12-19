import GapVariablePermutations.Article

namespace GapVariablePermutations.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,e,t⟩
  exact (Term.relabelEquiv e).symm_apply_apply t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,n,e,φ⟩
  exact (BoundedFormula.relabelEquiv e).symm_apply_apply φ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,n,t,r,φ⟩
  exact (BoundedFormula.mapTermRelEquiv t r).symm_apply_apply φ⟩

end GapVariablePermutations.Proofs
