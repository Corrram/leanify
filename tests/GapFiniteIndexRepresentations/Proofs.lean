import GapFiniteIndexRepresentations.Article

namespace GapFiniteIndexRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact FiniteIndexInductionEquiv.symm_apply_apply x⟩

end GapFiniteIndexRepresentations.Proofs
