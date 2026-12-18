import GapGaloisChoiceData.Article

namespace GapGaloisChoiceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  let := a.2.2.1
  let := a.2.2.2.1
  exact congrArg (Sigma.mk _) (a.2.2.2.2.2.2.1.choice_eq _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro a
  let := a.2.2.1
  let := a.2.2.2.1
  exact congrArg (Sigma.mk _) (a.2.2.2.2.2.2.1.choice_eq _ _)⟩

end GapGaloisChoiceData.Proofs
