import GapSubstructuresWithParameters.Article

namespace GapSubstructuresWithParameters.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,p,⟨A,h⟩⟩
  let _ := s
  exact p.reduct_withConstants h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,p⟩
  let _ := s
  exact ((Substructure.gi L ℕ).choice_eq _ _).trans ((Substructure.gi L ℕ).l_u_eq p)⟩

end GapSubstructuresWithParameters.Proofs
