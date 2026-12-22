import GapOreLocalizationScaling.Article

namespace GapOreLocalizationScaling.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,U,n,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,U,n,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨h⟩,x,⟨k⟩⟩
  exact OreLocalization.mul_inv_cancel x k⟩

end GapOreLocalizationScaling.Proofs
