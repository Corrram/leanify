import GapSpecialLinearGenerators.Article

namespace GapSpecialLinearGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact (SingleSpecialMatrix x).2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x i j hij
  change (Matrix.single x.2.1 x.2.1 x.2.2.2.val - Matrix.single x.2.2.1 x.2.2.1 x.2.2.2.val) i j = 0
  have h : ∀ a : Fin x.1, ¬ (a = i ∧ a = j) := fun _ h => hij (h.1.symm.trans h.2)
  simp only [Matrix.sub_apply, Matrix.single_apply, h, ite_false, sub_zero]⟩

end GapSpecialLinearGenerators.Proofs
