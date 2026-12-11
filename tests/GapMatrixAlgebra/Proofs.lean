import GapMatrixAlgebra.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, or about a graph, a
matrix or a polynomial built on such types, so its statement is Mathlib's and its proof is an
instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMatrixAlgebra.Proofs
open GapMatrixAlgebra Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ I _ _ A h; classical convert Matrix.isAdjMatrix_compl A h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ I _ _ A; exact Matrix.reverse_charpoly A⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ I _ _ A; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ I _ _ A h; exact h.transpose⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ I _ _ A h; exact h.transpose⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ _ _ I _ _ A h; exact Matrix.IsPrimitive.isIrreducible h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ I _ _ A h; exact h.transpose_hasOrthogonalCols⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ I _ _ A h; exact Matrix.separatingLeft_transpose_iff.mp h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ I _ _ A i j; exact Matrix.swap_comm i j⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ I _ _ A i j hij c; exact Matrix.det_transvection_of_ne i j hij c⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ _; infer_instance⟩

end GapMatrixAlgebra.Proofs
