import GapSortJF78.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF78.Proofs
open GapSortJF78 Leanify.Types CategoryTheory AlgebraicGeometry

/- subschemescover -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro I X U hU hI h; exact h, by
  unfold claim0; intro I X U hU hI h; have e : JFOpenSubschemesOpenCoverOf X U = _ := dite_eq_left h; delta JFOpenSubschemesOpenCoverOf at e; rw [e]; exact hI⟩
/- basicopen -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro I R _ s h; have e : JFSpecBasicOpenCoverOf s = _ := dite_eq_left h; delta JFSpecBasicOpenCoverOf at e; rw [e]; intro i; exact AlgebraicGeometry.isAffine_Spec _⟩
/- coproductaffine -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro I X h i; exact h i⟩
/- twomembers -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y; exact inferInstanceAs (Finite (PUnit ⊕ PUnit))⟩
/- twoaffine -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y h i; obtain ⟨h1, h2⟩ := h; rcases i with _ | _ <;> assumption⟩
/- subschemecover -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X I hI i; exact AlgebraicGeometry.isAffine_Spec _⟩

end GapSortJF78.Proofs
