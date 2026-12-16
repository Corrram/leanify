import GapSortJF19.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF19.Proofs
open GapSortJF19 Leanify.Types CategoryTheory

/- bialgebraobject -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Iso.refl _⟩⟩
/- coalgebraobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Iso.refl _⟩⟩
/- topmodulesepi -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; have := h; exact inferInstanceAs (Epi _)⟩

end GapSortJF19.Proofs
