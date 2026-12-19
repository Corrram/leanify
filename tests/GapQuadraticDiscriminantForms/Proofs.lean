import GapQuadraticDiscriminantForms.Article

namespace GapQuadraticDiscriminantForms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl⟩

end GapQuadraticDiscriminantForms.Proofs
