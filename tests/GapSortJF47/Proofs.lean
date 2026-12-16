import GapSortJF47.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF47.Proofs
open GapSortJF47 Leanify.Types CategoryTheory

/- fgmoduleiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨φ, rfl, e⟩ := h; cases e; constructor
  · intro h; have := h; exact CategoryTheory.ConcreteCategory.bijective_of_isIso (FGModuleCat.ofHom φ)
  · intro hb; refine ⟨FGModuleCat.ofHom (LinearEquiv.ofBijective φ hb).symm.toLinearMap, ?_, ?_⟩
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (LinearEquiv.ofBijective φ hb).symm_apply_apply x
    · refine CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_; exact (LinearEquiv.ofBijective φ hb).apply_symm_apply x⟩

end GapSortJF47.Proofs
