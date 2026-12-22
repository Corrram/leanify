import GapSortJF12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF12.Proofs
open GapSortJF12 Leanify.Types CategoryTheory

/- locallyinjectiveiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ A _ _ J F G α h; have := h; have : IsIso (JFPreMap C α) := inferInstance; exact inferInstanceAs (CategoryTheory.Presheaf.IsLocallyInjective J (JFPreMap C α))⟩
/- locallysurjectiveiso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ A _ _ J F G α h; have := h; have : IsIso (JFPreMap C α) := inferInstance; exact inferInstanceAs (CategoryTheory.Presheaf.IsLocallySurjective J (JFPreMap C α))⟩

end GapSortJF12.Proofs
