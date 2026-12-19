import GapAdicSequenceMaps.Article

namespace GapAdicSequenceMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,f,n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,f,x⟩
  exact AdicCompletion.map_mk I f x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,x,n⟩
  rfl⟩

end GapAdicSequenceMaps.Proofs
