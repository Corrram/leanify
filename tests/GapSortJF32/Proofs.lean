import GapSortJF32.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF32.Proofs
open GapSortJF32 Leanify.Types CategoryTheory

/- addmagmaiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- addmagmaobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i hX hY hi hfin; subst hX; subst hY; obtain ⟨i⟩ := hi; exact Finite.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom).2⟩
/- addmonoidiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- addcommmonoidiso -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- addgroupiso -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩
/- abgroupiso -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; exact CategoryTheory.ConcreteCategory.isIso_iff_bijective _⟩

end GapSortJF32.Proofs
