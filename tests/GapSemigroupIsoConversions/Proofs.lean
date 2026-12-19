import GapSemigroupIsoConversions.Article

namespace GapSemigroupIsoConversions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,e,x⟩
  exact (e.semigrpIsoToMulEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,e,x⟩
  exact (e.addSemigrpIsoToAddEquiv).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,e,x⟩
  exact (e.magmaCatIsoToMulEquiv).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X,Y,e,x⟩
  exact (e.addMagmaCatIsoToAddEquiv).symm_apply_apply x⟩

end GapSemigroupIsoConversions.Proofs
