import GapUnblockJB7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB7.Proofs
open GapUnblockJB7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro I w ⟨s, rfl⟩ i; refine ⟨s.nonneg i, ?_⟩
  by_cases h : i ∈ s.weights.support
  · exact (Finset.single_le_sum (f := s.weights) (fun j _ => s.nonneg j) h).trans_eq s.total
  · rw [Finsupp.notMem_support_iff.1 h]; exact zero_le_one⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun X _ _ I z hz _ _ _ => hz, by
  unfold claim1; intro X _ _ I w hw c f hf; rw [dite_eq_left hw, funext hf]; exact Convexity.iConvexComb_const _ _⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro X _ _ I z ⟨w, rfl⟩ s t; refine ⟨fun _ => ⟨w, rfl⟩, fun ht _ => ⟨?_, fun _ => ⟨w, rfl⟩⟩⟩
  rw [dite_eq_left ⟨w, rfl⟩] at ht; exact ⟨_, (funext ht).symm⟩, by
  unfold claim2; rintro X _ _ I _ ⟨w, rfl⟩ f u hu b hb
  rw [dite_eq_left ⟨w, rfl⟩, JBWeights_choose] at hu
  obtain rfl := funext hu
  rw [dite_eq_left ⟨_, rfl⟩, JBWeights_choose] at hb
  rw [dite_eq_left ⟨w, rfl⟩, JBWeights_choose, hb]; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ Y _ i; exact i.equiv.symm.compactSpace⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ Y _ i z hz x y hy h; subst hz hy; exact OnePoint.coe_ne_infty x (i.equiv.symm.injective h)⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun X _ _ Y _ _ z hz _ _ => ⟨inferInstance, 0, by ext x; simp [hz]⟩, by
  unfold claim5; intro X _ _ Y _ i f hf g hg y; rw [hg]
  induction i.equiv y using OnePoint.rec <;> simp [hf]⟩

end GapUnblockJB7.Proofs
