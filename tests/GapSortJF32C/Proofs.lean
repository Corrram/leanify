import GapSortJF32C.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF32C.Proofs
open GapSortJF32C Leanify.Types CategoryTheory

/- boolringiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; constructor
  · intro h; have := h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (BoolRing.ofHom φ)
  · intro hb; refine ⟨BoolRing.ofHom (RingEquiv.ofBijective φ hb).symm.toRingHom, ?_, ?_⟩
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (RingEquiv.ofBijective φ hb).symm_apply_apply x
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (RingEquiv.ofBijective φ hb).apply_symm_apply x⟩
/- boolringobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i hX hY hi hfin; subst hX; subst hY; obtain ⟨i⟩ := hi; exact Finite.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso i.hom).2⟩

end GapSortJF32C.Proofs
