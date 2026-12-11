import GapMatrices3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMatrices3.Proofs
open GapMatrices3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ I _ _ A B b h; exact Matrix.BlockTriangular.add h.1 h.2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ I _ _ b; exact Matrix.blockTriangular_one⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ I _ _ A j v; exact Matrix.updateRow_transpose⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ I _ _ A j v; exact Matrix.updateCol_transpose⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ I _ _ v w; exact Matrix.transpose_vecMulVec v w⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ I _ _ A B h; exact Matrix.RowEquivalent.symm h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ I _ _ A; exact Matrix.RowEquivalent.refl A⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ I _ _ i c
  show Matrix.det (Matrix.rowScale i c) = c
  rw [Matrix.rowScale, Matrix.det_diagonal, Finset.prod_pi_mulSingle']
  simp⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ I _ _ S A h; exact Matrix.transpose_mem_matrix_iff.mpr h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ I _ _ A B J h
  show (A + B).transpose * J = J * -(A + B)
  have h1 : A.transpose * J = J * -A := h.1
  have h2 : B.transpose * J = J * -B := h.2
  rw [Matrix.transpose_add, Matrix.add_mul, h1, h2, neg_add, Matrix.mul_add]⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ I _ _ A J h; exact h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro K _ _ _ I _ _ _; exact Matrix.IsTotallyNonneg.one⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ I _ _ _ A h; exact Matrix.IsReducedRowEchelon.isRowEchelon h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ I _ _ _ v i h; exact Matrix.circulant_isSymm_apply h i⟩

end GapMatrices3.Proofs
