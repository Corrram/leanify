import GapUnblockJB36.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB36.Proofs
open GapUnblockJB36 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro x hx y hy E _ _ _ s _ _; exact ⟨hx, hy.2⟩, by
  unfold claim0; intro r hr R hR E _ _ _ c φ h x
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  rw [h, dite_eq_left ⟨hr, hR.2⟩, ← Function.notMem_support, ContDiffBump.support_eq, Metric.mem_ball, dist_eq_norm, not_lt]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro x hx y hy E _ _ _ s _ _; exact ⟨hx, hy.2⟩, by
  unfold claim1; intro r hr R hR E _ _ _ c φ h x hx
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  rw [h, dite_eq_left ⟨hr, hR.2⟩]
  exact ContDiffBump.one_of_mem_closedBall _ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx)⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro x hx y hy E _ _ _ s _ _; exact ⟨hx, hy.2⟩, by
  unfold claim2; intro r hr R hR E _ _ _ c φ h
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  rw [funext h, dite_eq_left ⟨hr, hR.2⟩]
  exact ContDiffBump.contDiff _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro I X _ U f x ⟨p, hp⟩ h
  obtain ⟨i, hi⟩ := p.eventuallyEq_one' x trivial
  exact ⟨i, (h i x).2 ((hp i x).symm.trans hi.self_of_nhds)⟩⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; assumption, by
  unfold claim4; rintro I X _ U f H
  rw [dite_eq_left H]; exact ⟨H.choose.toPartitionOfUnity, fun i x => rfl⟩⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; assumption, by
  unfold claim5; rintro I X _ U f H hs i
  rw [dite_eq_left H]
  have e : (H.choose : I → C(X, ℝ)) = fun i => H.choose i := rfl
  have : H.choose.IsSubordinate U := fun j => by
    have : (⇑(H.choose j) : X → ℝ) = f j := funext (H.choose_spec j)
    rw [this]; exact hs j
  exact this.toPartitionOfUnity i⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro K _ E _ _ z s h; exact h, by
  unfold claim6; intro K _ E _ _ f U _; exact ⟨MeromorphicOn.divisor f U, fun z => rfl⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X _ _ U hU D ⟨d, hd⟩
  have := d.finiteSupport hU
  refine this.subset fun z hz => ?_
  simpa [hd] using hz⟩

end GapUnblockJB36.Proofs
