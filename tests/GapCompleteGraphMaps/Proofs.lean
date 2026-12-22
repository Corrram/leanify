import GapCompleteGraphMaps.Article

namespace GapCompleteGraphMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,H,f,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,V,f,i⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,W,f,x⟩
  exact f.symm_apply_apply x⟩

end GapCompleteGraphMaps.Proofs
