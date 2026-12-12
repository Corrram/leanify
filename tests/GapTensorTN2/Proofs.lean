import GapTensorTN2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTensorTN2.Proofs
open GapTensorTN2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ M _ _ N _ _ P _ _ t
  induction t with
  | tmul x p =>
    induction x with
    | tmul m n => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; simp⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; simp⟩

end GapTensorTN2.Proofs
