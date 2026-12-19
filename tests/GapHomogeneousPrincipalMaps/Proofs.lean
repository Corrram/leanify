import GapHomogeneousPrincipalMaps.Article

namespace GapHomogeneousPrincipalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,G,g,f,d,y,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,G,g,f,x⟩
  exact DFunLike.congr_fun (HomogeneousLocalization.Away.map_id G f) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,G,g,d,e,f,y⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,G,g,d,n,f,x⟩
  rfl⟩

end GapHomogeneousPrincipalMaps.Proofs
