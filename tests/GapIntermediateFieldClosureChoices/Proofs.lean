import GapIntermediateFieldClosureChoices.Article

namespace GapIntermediateFieldClosureChoices.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,S⟩
  exact (IntermediateField.gi.choice_eq _ _).trans (IntermediateField.gi.l_u_eq S)⟩

end GapIntermediateFieldClosureChoices.Proofs
