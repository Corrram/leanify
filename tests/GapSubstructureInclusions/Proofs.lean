import GapSubstructureInclusions.Article

namespace GapSubstructureInclusions.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,p,⟨q,h⟩⟩
  let _ := s
  exact Embedding.ext (fun x => rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,p⟩
  let _ := s
  exact fun x => rfl⟩

end GapSubstructureInclusions.Proofs
