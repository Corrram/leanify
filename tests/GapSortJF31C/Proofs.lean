import GapSortJF31C.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF31C.Proofs
open GapSortJF31C Leanify.Types CategoryTheory

/- semiringiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- semiringobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i hX hY hi hfin; subst hX; subst hY; obtain ⟨i⟩ := hi; exact Finite.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom).2⟩
/- commsemiringiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- commsemiringobject -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i hX hY hi hfin; subst hX; subst hY; obtain ⟨i⟩ := hi; exact Finite.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom).2⟩

end GapSortJF31C.Proofs
