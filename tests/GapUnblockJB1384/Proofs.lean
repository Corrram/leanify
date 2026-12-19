import GapUnblockJB1384.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1384.Proofs
open GapUnblockJB1384 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ : Nonempty (Fin z.n) := Fin.pos_iff_nonempty.mp z.pos
  exact ((z.e.adjustToOrientation z.o).norm_eq_one z.i).trans (z.e.norm_eq_one z.i).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ : Nonempty (Fin z.n) := Fin.pos_iff_nonempty.mp z.pos
  exact z.e.adjustToOrientation_apply_eq_or_eq_neg z.o z.i⟩

end GapUnblockJB1384.Proofs
