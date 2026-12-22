import GapUnblockJB16.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB16.Proofs
open GapUnblockJB16 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun X _ Z _ Y _ _ W _ _ t ht _ x y h => h.map ht, by
  unfold claim0; intro X _ Z _ Y _ i W _ j f hf g hg; subst hg
  refine j.equiv.symm.continuous.comp ?_
  have hc : Continuous (SeparationQuotient.mk ∘ f) := SeparationQuotient.continuous_mk.comp hf
  have hh : ∀ x y : X, Inseparable x y → (SeparationQuotient.mk ∘ f) x = (SeparationQuotient.mk ∘ f) y := fun x y h => (h.map hc).eq
  have e : (fun c : Y => SeparationQuotient.mk (f (Function.surjInv SeparationQuotient.surjective_mk (i.equiv c)))) = SeparationQuotient.lift (SeparationQuotient.mk ∘ f) hh ∘ i.equiv := by
    ext c; conv_rhs => rw [Function.comp_apply, ← Function.surjInv_eq SeparationQuotient.surjective_mk (i.equiv c)]
    rfl
  exact e ▸ (SeparationQuotient.continuous_lift hc).comp i.equiv.continuous⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro Z X _ Y _ i c f _ g z hz hg; subst hz hg; simp [JBInfinityOf]⟩

end GapUnblockJB16.Proofs
