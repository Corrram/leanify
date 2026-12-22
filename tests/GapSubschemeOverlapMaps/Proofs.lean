import GapSubschemeOverlapMaps.Article

namespace GapSubschemeOverlapMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,I⟩
  exact I.gluedHomeo.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,I,U⟩
  exact I.glueData.t_id U⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,I,U,V,W⟩
  exact pullback.lift_fst _ _ _⟩

end GapSubschemeOverlapMaps.Proofs
