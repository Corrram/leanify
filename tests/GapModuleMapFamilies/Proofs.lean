import GapModuleMapFamilies.Article

namespace GapModuleMapFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x h
  exact (Submodule.compatibleMaps x.2.1 x.2.2).add_mem h h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x h
  exact (LinearMap.finiteRange R x.1 x.2.1).add_mem h h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  exact congrArg (Sigma.mk x.1) ((LinearMap.ringLmapEquivSelf R R x.1).apply_symm_apply x.2)⟩

end GapModuleMapFamilies.Proofs
