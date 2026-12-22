import GapSortJF30.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF30.Proofs
open GapSortJF30 Leanify.Types CategoryTheory

/- split -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.toHasMultiplicativeReduction⟩
/- minimalmodel -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ _ K _ _ _ W; exact (inferInstance : WeierstrassCurve.IsMinimal R (W.minimal R))⟩

end GapSortJF30.Proofs
