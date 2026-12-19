import GapImagesOfPolynomialSubstitution.Article

namespace GapImagesOfPolynomialSubstitution.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  change Polynomial.eval D.t (Polynomial.mapAlg D.R D.A D.p) = Polynomial.eval₂ (algebraMap D.R D.A) D.t D.p
  rw [Polynomial.mapAlg_eq_map, Polynomial.eval_map]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  exact Polynomial.mapAlg_eq_map D.A D.p⟩

end GapImagesOfPolynomialSubstitution.Proofs
