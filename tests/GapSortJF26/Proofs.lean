import GapSortJF26.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF26.Proofs
open GapSortJF26 Leanify.Types CategoryTheory

/- hypercoverdense -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ D _ J K F h; refine ⟨fun X => ?_⟩; have := h
  refine K.superset_covering ?_ (F.oneHypercoverDenseData J K X).mem₀
  rintro Y _ ⟨_, a, _, h, rfl⟩
  cases h
  exact ⟨{ fac := rfl, ..}⟩⟩

end GapSortJF26.Proofs
