import GapFraisseAgeClasses.Article

namespace GapFraisseAgeClasses.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,⟨s,h,j⟩⟩
  let _ := s
  let _ := h
  exact ⟨j,rfl⟩⟩

end GapFraisseAgeClasses.Proofs
