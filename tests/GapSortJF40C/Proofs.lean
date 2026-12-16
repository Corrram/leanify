import GapSortJF40C.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF40C.Proofs
open GapSortJF40C Leanify.Types CategoryTheory

/- changeto -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact (WeierstrassCurve.map_variableChange _ _ _).symm⟩

end GapSortJF40C.Proofs
