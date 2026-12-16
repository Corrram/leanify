import GapSortJF37.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF37.Proofs
open GapSortJF37 Leanify.Types CategoryTheory

/- freemodule -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨hb, rfl, rfl⟩ := h; exact ⟨(ModuleCat.free _).mapIso (Equiv.ofBijective _ hb).toIso⟩⟩

end GapSortJF37.Proofs
