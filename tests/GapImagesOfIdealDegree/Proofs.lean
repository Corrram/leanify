import GapImagesOfIdealDegree.Article

namespace GapImagesOfIdealDegree.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  change D.p ∈ Polynomial.degreeLE D.R D.n ∧ D.p ∈ D.I ↔ _
  rw [Polynomial.mem_degreeLE]⟩

end GapImagesOfIdealDegree.Proofs
