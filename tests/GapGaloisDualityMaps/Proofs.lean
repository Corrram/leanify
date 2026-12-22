import GapGaloisDualityMaps.Article

namespace GapGaloisDualityMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,p,B,q,f,g,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,p,B,q,f,g,h⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,p,B,q,e⟩
  intro x y
  exact ⟨rfl,rfl⟩⟩

end GapGaloisDualityMaps.Proofs
