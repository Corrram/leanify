import GapImagesOfVariableSplittings.Article

namespace GapImagesOfVariableSplittings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  exact (MvPolynomial.commAlgEquiv D.R D.I D.J).symm_apply_apply _⟩

end GapImagesOfVariableSplittings.Proofs
