import GapSortJF31.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF31.Proofs
open GapSortJF31 Leanify.Types CategoryTheory

/- ringiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- commringiso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- magmaiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- magmaobject -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i hX hY hi hfin; subst hX; subst hY; obtain ⟨i⟩ := hi; exact Finite.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom).2⟩
/- semigroupiso -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- semigroupobject -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hX hY hi hfin; subst hX; subst hY; obtain ⟨i⟩ := hi; exact Finite.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom).2⟩
/- monoidiso -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- commmonoidiso -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩

end GapSortJF31.Proofs
