import GapSortJF44.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF44.Proofs
open GapSortJF44 Leanify.Types CategoryTheory

/- algebraiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- algebraobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨φ, hφ, e⟩ := h; exact congrArg Sigma.fst e⟩
/- commalgebraiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩

end GapSortJF44.Proofs
