import GapOreUnitLaws.Article

namespace GapOreUnitLaws.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,x⟩
  exact (OreLocalization.numeratorUnit x).val_inv⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,x⟩
  exact pow_one x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,x⟩
  exact one_mul x⟩

end GapOreUnitLaws.Proofs
