import GapSortJF25.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF25.Proofs
open GapSortJF25 Leanify.Types CategoryTheory

/- respects -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ K h; have := h; exact (inferInstance : K.RespectsIso)⟩
/- notrespects -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ K h h1; have := h1; exact h (inferInstance : K.RespectsIso)⟩
/- overcomposition -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ K X h; have := h
  exact (inferInstance : ((CategoryTheory.Precoverage.over X K).comap (CategoryTheory.Functor.id (CategoryTheory.Over X))).IsStableUnderComposition)⟩
/- preservedpullbacks -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _ K F h; have := h; exact (inferInstance : K.PullbacksPreservedBy F)⟩
/- notgenerates -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ K J L hL h h1; subst hL; exact h h1.toGrothendieck_eq.symm⟩
/- underlyingisos -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; exact inferInstance⟩

end GapSortJF25.Proofs
