import GapDeviceQB2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQB2.Proofs
open GapDeviceQB2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact Filter.univ_mem⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim1; intros; rename_i hK hI; split <;> first | infer_instance | exact absurd (⟨hK, hI⟩ : QBIsPositiveCompactOf _) ‹_›⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim2; intros; rename_i hK hI; split <;> first | infer_instance | exact absurd (⟨hK, hI⟩ : QBIsPositiveCompactOf _) ‹_›⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intros; rename_i hS; split <;> first | exact Subgroup.one_mem _ | exact absurd hS ‹_›⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intros; rename_i hS; split <;> first | exact AddSubgroup.zero_mem _ | exact absurd hS ‹_›⟩
end GapDeviceQB2.Proofs
