import GapPresentationTowers.Article

namespace GapPresentationTowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  let _ := d.rs
  let _ := d.rt
  let _ := d.as₁
  let _ := d.as₂
  let _ := d.as₃
  let _ := d.tower
  exact congrArg (Nat.cast : ℕ → ℝ) (Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension d.Q.toPreSubmersivePresentation d.P.toPreSubmersivePresentation)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d
  rfl⟩

end GapPresentationTowers.Proofs
