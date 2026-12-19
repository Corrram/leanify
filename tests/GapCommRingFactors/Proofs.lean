import GapCommRingFactors.Article

namespace GapCommRingFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I d
  exact congrArg (fun z => (⟨d.1,d.2,z⟩ : CommRingProductProjection I)) (CategoryTheory.Limits.limit.isoLimitCone_inv_π (⟨_, CommRingCat.piFanIsLimit d.1⟩ : CategoryTheory.Limits.LimitCone (CategoryTheory.Discrete.functor d.1)) ⟨d.2⟩)⟩

end GapCommRingFactors.Proofs
