import GapLocalizedTensorExtensionMaps.Article

namespace GapLocalizedTensorExtensionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,M,x⟩
  exact (Localization.tensorLeftAlgEquiv M S).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,M,x⟩
  exact (Localization.tensorRightAlgEquiv M S).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,M,x⟩
  exact (LocalizedModule.equivTensorProduct M S).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,⟨h⟩,x⟩
  rfl⟩

end GapLocalizedTensorExtensionMaps.Proofs
