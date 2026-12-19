import GapImagesOfPolynomialSequenceAssembly.Article

namespace GapImagesOfPolynomialSequenceAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  change D.f D.n ≠ 0
  intro he
  have t := D.h D.n
  rw [he, Polynomial.degree_zero] at t
  exact WithBot.coe_ne_bot t.symm⟩

end GapImagesOfPolynomialSequenceAssembly.Proofs
