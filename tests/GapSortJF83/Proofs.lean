import GapSortJF83.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF83.Proofs
open GapSortJF83 Leanify.Types CategoryTheory AlgebraicGeometry

/- verticalline -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ W u hu a J hJ h h2; subst h; subst h2; exact ⟨rfl, Ideal.subset_span (Set.mem_singleton _)⟩⟩
/- graphfunction -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ W u hu a J hJ h h2; subst h; subst h2; exact ⟨rfl, Ideal.subset_span (Set.mem_singleton _)⟩⟩
/- pointideal -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ W u hu p a J hJ h h2 h3; subst h; subst h2; subst h3; exact ⟨rfl, Ideal.subset_span (Set.mem_insert _ _)⟩⟩
/- productmember -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro R _ W u hu I hI J hJ P hP; exact hI.trans hJ.symm, by
  unfold claim3; intro R _ W u hu I hI J hJ P hP h h2; obtain ⟨_, u⟩ := u; replace hu := hu.symm; subst hu; obtain ⟨_, I⟩ := I; replace hI := hI.symm; subst hI; obtain ⟨_, J⟩ := J; replace hJ := hJ.symm; subst hJ; subst h; have e : JFCurveIdealProdOf ⟨W, I⟩ ⟨W, J⟩ = _ := dite_eq_left rfl; delta JFCurveIdealProdOf at e; have h2 := (congrArg (fun K => JFCurveFunctionMemOf K ⟨W, u⟩) e).mp h2; obtain ⟨h, h2⟩ := h2; have h2 : u ∈ I * J := h2; exact ⟨rfl, Ideal.mul_le_left h2⟩⟩

end GapSortJF83.Proofs
