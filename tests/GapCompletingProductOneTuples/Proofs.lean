import GapCompletingProductOneTuples.Article

namespace GapCompletingProductOneTuples.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact congrArg (Sigma.mk x.1) ((Equiv.Perm.VectorsProdEqOne.equivVector G x.1).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ x
  exact congrArg (Sigma.mk x.1) ((Equiv.Perm.VectorsProdEqOne.equivVector G x.1).apply_symm_apply x.2)⟩

end GapCompletingProductOneTuples.Proofs
