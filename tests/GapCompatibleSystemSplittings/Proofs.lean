import GapCompatibleSystemSplittings.Article

namespace GapCompatibleSystemSplittings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,l,X,i⟩
  intro s w F f b g j x
  exact ((InverseSystem.PEquivOn.restrict g (show Set.Iio i ⊆ Set.Iic i from Set.Iio_subset_Iic_self)).equiv j).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,l,X,i⟩
  intro s w F f b k g j x
  exact ((InverseSystem.pEquivOnGlue k g).equiv j).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I,l,X,i⟩
  intro s w F f b d k g H j x
  exact ((InverseSystem.pEquivOnSucc k g H).equiv j).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨I,l,X,i⟩
  intro s w F f b d k g v H j x
  exact ((InverseSystem.pEquivOnLim k g v H).equiv j).symm_apply_apply x⟩

end GapCompatibleSystemSplittings.Proofs
