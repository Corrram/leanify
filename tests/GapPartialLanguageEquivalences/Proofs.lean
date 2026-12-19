import GapPartialLanguageEquivalences.Article

namespace GapPartialLanguageEquivalences.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,f⟩
  let _ := s
  exact fun x => rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,s,f,⟨p,h⟩,⟨q,j⟩⟩
  exact ⟨rfl,rfl⟩⟩

end GapPartialLanguageEquivalences.Proofs
