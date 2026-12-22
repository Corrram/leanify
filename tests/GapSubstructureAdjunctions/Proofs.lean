import GapSubstructureAdjunctions.Article

namespace GapSubstructureAdjunctions.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,⟨f,h⟩,p⟩
  let _ := s
  exact ((Substructure.gciMapComap h).choice_eq _ _).trans ((Substructure.gciMapComap h).u_l_eq p)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,⟨f,h⟩,p⟩
  let _ := s
  exact ((Substructure.giMapComap h).choice_eq _ _).trans ((Substructure.giMapComap h).l_u_eq p)⟩

end GapSubstructureAdjunctions.Proofs
