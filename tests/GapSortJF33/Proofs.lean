import GapSortJF33.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF33.Proofs
open GapSortJF33 Leanify.Types CategoryTheory

/- finitegroupiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; constructor
  · intro h; have := h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (FiniteGrp.ofHom φ)
  · intro hb; refine ⟨FiniteGrp.ofHom (MulEquiv.ofBijective φ hb).symm.toMonoidHom, ?_, ?_⟩
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (MulEquiv.ofBijective φ hb).symm_apply_apply x
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (MulEquiv.ofBijective φ hb).apply_symm_apply x⟩
/- finitegroupobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨hX, hY, ⟨i⟩⟩ := h; subst hX; subst hY; have hb := Nat.card_eq_of_bijective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom); simp only [cardOf, Set.ncard_univ]; exact_mod_cast hb⟩
/- finiteaddgroupiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; constructor
  · intro h; have := h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (FiniteAddGrp.ofHom φ)
  · intro hb; refine ⟨FiniteAddGrp.ofHom (AddEquiv.ofBijective φ hb).symm.toAddMonoidHom, ?_, ?_⟩
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (AddEquiv.ofBijective φ hb).symm_apply_apply x
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (AddEquiv.ofBijective φ hb).apply_symm_apply x⟩
/- finiteaddgroupobject -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨hX, hY, ⟨i⟩⟩ := h; subst hX; subst hY; have hb := Nat.card_eq_of_bijective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom); simp only [cardOf, Set.ncard_univ]; exact_mod_cast hb⟩

end GapSortJF33.Proofs
