import GapAlgebraicLanguageEmbeddings.Article

namespace GapAlgebraicLanguageEmbeddings.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,⟨f,h,j⟩⟩
  let _ := s
  let _ := h
  exact Hom.ext (fun _ => rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,g⟩
  rfl⟩

end GapAlgebraicLanguageEmbeddings.Proofs
