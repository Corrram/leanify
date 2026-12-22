import GapArrayReassociation.Article

namespace GapArrayReassociation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b,c,x⟩
  dsimp only [HolorIndex.assocLeft, HolorIndex.assocRight]
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b,c,x⟩
  dsimp only [Holor.assocLeft, Holor.assocRight]
  simp⟩

end GapArrayReassociation.Proofs
