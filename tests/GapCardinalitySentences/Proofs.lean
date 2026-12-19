import GapCardinalitySentences.Article

namespace GapCardinalitySentences.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,k,s,n⟩
  let _ := s
  simpa using (Sentence.realize_cardGe (L := L) (M := Fin k) n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,o,⟨s,h⟩,x⟩
  let _ := o
  let _ := s
  exact h.relMap_leSymb x⟩

end GapCardinalitySentences.Proofs
