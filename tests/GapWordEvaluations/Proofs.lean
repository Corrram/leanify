import GapWordEvaluations.Article

namespace GapWordEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  exact congrArg (Sigma.mk x.1) (FreeSemigroup.lift.symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  exact congrArg (Sigma.mk x.1) (FreeAddSemigroup.lift.symm_apply_apply x.2)⟩

end GapWordEvaluations.Proofs
