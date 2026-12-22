import GapSortJF18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF18.Proofs
open GapSortJF18 Leanify.Types CategoryTheory

/- finiteetale -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ A _ _ X h; obtain ⟨rfl, h⟩ := h; exact h.2⟩
/- finiteetaleiso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ X Y f h; have := h.1; let e := CommAlgCat.algEquivOfIso (CategoryTheory.asIso f); have h1 := h.2.1; have h2 := h.2.2
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩⟩
/- semimoduleobject -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Iso.refl _⟩⟩
/- fgmodulesmono -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; have := h; exact inferInstanceAs (Mono _)⟩

end GapSortJF18.Proofs
