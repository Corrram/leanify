import GapUnblockJB1385.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1385.Proofs
open GapUnblockJB1385 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ : Nonempty (Fin z.n) := Fin.pos_iff_nonempty.mp z.pos
  exact z.e.orientation_adjustToOrientation z.o⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact z.o.finOrthonormalBasis_orientation z.pos z.dim⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact (z.o.finOrthonormalBasis z.pos z.dim).norm_eq_one z.i⟩

end GapUnblockJB1385.Proofs
