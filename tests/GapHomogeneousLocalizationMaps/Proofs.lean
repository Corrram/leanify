import GapHomogeneousLocalizationMaps.Article

namespace GapHomogeneousLocalizationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,G,g,U,x⟩
  exact DFunLike.congr_fun (HomogeneousLocalization.map_id G U) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,G,g,U,x⟩
  exact DFunLike.congr_fun (HomogeneousLocalization.map_id G U) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,G,g,U,V,f,h,x⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,G,g,P,Q,f,h,x⟩
  exact HomogeneousLocalization.val_localRingHom x⟩

end GapHomogeneousLocalizationMaps.Proofs
