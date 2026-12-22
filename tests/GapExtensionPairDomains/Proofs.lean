import GapExtensionPairDomains.Article

namespace GapExtensionPairDomains.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,⟨⟨x,y⟩,h⟩⟩
  let _ := s
  exact fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

end GapExtensionPairDomains.Proofs
