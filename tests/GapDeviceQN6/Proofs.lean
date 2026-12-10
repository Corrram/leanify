import GapDeviceQN6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQN6.Proofs
open GapDeviceQN6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact ⟨_, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact mul_comm _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact PowerSeries.IsWeierstrassDivisor.of_map_ne_zero ‹_›⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; exact ⟨inferInstance, ‹_›⟩, by
  unfold claim3; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; rw [QNWeierstrassDivSelf ‹QNNonzeroModMaxOf _›]; simp⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; exact ⟨inferInstance, ‹_›⟩, by
  unfold claim4; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; rw [QNWeierstrassModSelf ‹QNNonzeroModMaxOf _›]; exact ⟨_, hK, ⟨fun h => by simp at h⟩⟩⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; exact ⟨hc, ‹_›⟩, by
  unfold claim5; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; have hg := ‹QNNonzeroModMaxOf _›; refine ⟨_, hK, ?_⟩; unfold QNWeierstrassPolyOf; split_ifs with h; swap; exact (h ⟨hc, hg⟩).elim; exact PowerSeries.isDistinguishedAt_weierstrassDistinguished _⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; exact ⟨hc, ‹_›⟩, by
  unfold claim6; intros; obtain ⟨K, hK, hc⟩ := ‹QNAdicCompleteIdealOf _›; have hm : K = IsLocalRing.maximalIdeal _ := SetLike.ext fun x => (Set.ext_iff.mp hK x).trans (‹∀ _, _ ↔ _› x); subst hm; have := hc; have hg := ‹QNNonzeroModMaxOf _›; unfold QNWeierstrassUnitOf; split_ifs with h; swap; exact (h ⟨hc, hg⟩).elim; exact ((PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit h.2).isUnit.map (PowerSeries.map (IsLocalRing.residue _))).ne_zero⟩
end GapDeviceQN6.Proofs
