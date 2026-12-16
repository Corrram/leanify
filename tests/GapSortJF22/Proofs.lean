import GapSortJF22.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF22.Proofs
open GapSortJF22 Leanify.Types CategoryTheory

/- topgen -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K J h; obtain ⟨rfl, rfl⟩ := h; rfl⟩
/- topsub -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro J h; subst h; exact TopCat.subcanonical_grothendieckTopology⟩
/- topiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K h; subst h; exact (inferInstance : TopCat.precoverage.{0}.HasIsos)⟩
/- topbase -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K h; subst h; exact (inferInstance : TopCat.precoverage.{0}.IsStableUnderBaseChange)⟩

end GapSortJF22.Proofs
