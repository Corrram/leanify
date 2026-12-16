import GapSortJF37B.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF37B.Proofs
open GapSortJF37B Leanify.Types CategoryTheory

/- freealgebra -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨hb, rfl, rfl⟩ := h; exact ⟨(AlgCat.free _).mapIso (Equiv.ofBijective _ hb).toIso⟩⟩

end GapSortJF37B.Proofs
