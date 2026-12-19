import GapImagesOfSuccessorVariables.Article

namespace GapImagesOfSuccessorVariables.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact MvPolynomial.finSuccEquiv_X_zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  exact MvPolynomial.finSuccEquiv_X_succ⟩

end GapImagesOfSuccessorVariables.Proofs
