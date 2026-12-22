import GapTwoSidedIdealCorrespondences.Article

namespace GapTwoSidedIdealCorrespondences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I⟩
  exact TwoSidedIdeal.orderIsoRingCon.symm_apply_apply I⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I⟩
  exact TwoSidedIdeal.orderIsoIsTwoSided.symm_apply_apply I⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I⟩
  exact TwoSidedIdeal.opOrderIso.symm_apply_apply I⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,I⟩
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨R,r,I,J⟩
  exact TwoSidedIdeal.coeOrderEmbedding.le_iff_le⟩

end GapTwoSidedIdealCorrespondences.Proofs
