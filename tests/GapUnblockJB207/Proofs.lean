import GapUnblockJB207.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB207.Proofs
open GapUnblockJB207 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact MeasureTheory.measure_univ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ _ x
  exact fun y => mul_comm x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro x
  let := x.field
  let := x.ord
  let := x.val
  exact IsLocalRing.residue_surjective x.x⟩

end GapUnblockJB207.Proofs
