import GapUnblockJB27.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB27.Proofs
open GapUnblockJB27 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ _ _ e ⟨s, _⟩
  have h : TopologicalSpace.IsSeparable (closure (Submodule.span ℝ (Set.range s) : Set X)) :=
    ((Set.countable_range s).isSeparable.span).closure
  have hu : closure (Submodule.span ℝ (Set.range s) : Set X) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => mem_closure_of_tendsto (SchauderBasis.tendsto_proj s x) (Filter.Eventually.of_forall fun n => ?_)
    rw [SchauderBasis.proj_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hu] at h; exact TopologicalSpace.isSeparable_univ_iff.1 h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ Y _ f D ⟨d, rfl⟩ h
  exact ⟨Delone.DeloneSet.mapIsometry (IsometryEquiv.mk (Equiv.ofBijective f ⟨h.1.injective, h.2⟩) h.1) d, rfl⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact fun X _ Y _ Z _ f hf g hg => hg.comp hf⟩

end GapUnblockJB27.Proofs
