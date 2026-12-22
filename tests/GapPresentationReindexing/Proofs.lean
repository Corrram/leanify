import GapPresentationReindexing.Article

namespace GapPresentationReindexing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  exact congrArg (Nat.cast : ℕ → ℝ) (Algebra.Presentation.dimension_reindex x.2.2.1.toPresentation x.2.2.2.1 x.2.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  exact Algebra.PreSubmersivePresentation.jacobian_reindex x.2.2.1.toPreSubmersivePresentation x.2.2.2.1 x.2.2.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ x
  rfl⟩

end GapPresentationReindexing.Proofs
