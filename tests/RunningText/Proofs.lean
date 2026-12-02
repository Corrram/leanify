import RunningText.Article
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace RunningText.Proofs
open RunningText Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ x => mul_inv_cancel x⟩
-- (the result follows from the last step of its proof)
theorem proof1 : obligation1 := fun _ _ h4 => h4
theorem proof2 : obligation2 := ⟨True.intro, fun _ ⟨h0, _⟩ => h0⟩
theorem proof3 : obligation3 := fun _ => ⟨True.intro, fun _ ⟨_, h1⟩ => h1⟩
theorem proof4 : obligation4 := fun _ _ => ⟨True.intro, fun b ⟨h0, h1⟩ => by nlinarith⟩
theorem proof5 : obligation5 := ⟨True.intro, fun x => sq_nonneg x⟩
theorem proof6 : obligation6 := ⟨True.intro, fun _ _ g => inv_mul_cancel g⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ x y => mul_comm x y⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ x y => mul_comm x y⟩
theorem proof9 : obligation9 := ⟨True.intro, fun _ _ x => add_zero x⟩
theorem proof10 : obligation10 := ⟨True.intro, fun _ _ x y => dist_comm x y⟩
theorem proof11 : obligation11 := ⟨True.intro, fun _ _ x y => mul_comm x y⟩
theorem proof12 : obligation12 := ⟨True.intro, fun a h => by positivity⟩
theorem proof13 : obligation13 := ⟨True.intro, fun _ _ _ hf => hf.comp hf⟩
theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ _ _ v c => smul_add c v v⟩
theorem proof15 : obligation15 := ⟨True.intro, fun _ _ _ _ x _ => add_zero x⟩
theorem proof16 : obligation16 := ⟨True.intro, fun _ _ _ _ _ y => add_zero y⟩
theorem proof17 : obligation17 := ⟨True.intro, fun _ _ x y => mul_comm x y⟩

end RunningText.Proofs
