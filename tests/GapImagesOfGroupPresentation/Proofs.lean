import GapImagesOfGroupPresentation.Article

namespace GapImagesOfGroupPresentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  change D.s.lift D.y.val = 1
  change D.y.val ∈ D.s.lift.ker
  rw [D.h]
  exact Subgroup.subset_normalClosure D.y.property⟩

end GapImagesOfGroupPresentation.Proofs
