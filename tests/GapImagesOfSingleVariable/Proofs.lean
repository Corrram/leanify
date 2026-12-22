import GapImagesOfSingleVariable.Article

namespace GapImagesOfSingleVariable.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.h
  change MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.X D.i : MvPolynomial D.I D.R) = _
  rw [MvPolynomial.eval₂_X]⟩

end GapImagesOfSingleVariable.Proofs
