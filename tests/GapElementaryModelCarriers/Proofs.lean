import GapElementaryModelCarriers.Article

namespace GapElementaryModelCarriers.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,T,M,⟨s,h⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,e⟩
  let _ := s
  exact Embedding.ext (fun x => rfl)⟩

end GapElementaryModelCarriers.Proofs
