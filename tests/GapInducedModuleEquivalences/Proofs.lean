import GapInducedModuleEquivalences.Article

namespace GapInducedModuleEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ e x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((Submodule.orderIsoMapComapOfBijective d.2.2.toLinearMap d.2.2.bijective).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ e x _
  exact (RestrictedImageEquiv x).2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  exact (RestrictedPreimageEquiv x).2.2.bijective⟩

end GapInducedModuleEquivalences.Proofs
