import GapSubstructureImages.Article

namespace GapSubstructureImages.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,f⟩
  let _ := s
  exact ⟨Embedding.subtype_comp_codRestrict f _ _, fun x => rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,f,p⟩
  let _ := s
  intro x
  rfl⟩

end GapSubstructureImages.Proofs
