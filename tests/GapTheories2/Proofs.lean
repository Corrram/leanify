import GapTheories2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTheories2.Proofs
open GapTheories2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; split_ifs <;> simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact Graph.loopSet_subset_incidenceSet _ h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; split; (rename_i h'; exact absurd h' h); rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; split; (rename_i h'; exact h'.isLink_other.inc_right); exact h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i a; split; (apply WithZero.coe_injective; rw [WithZero.coe_unzero]; simp); (rename_i h; exact absurd (by simp) h)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i a; split; (apply WithOne.coe_injective; rw [WithOne.coe_unone]; simp); (rename_i h; exact absurd (by simp) h)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact Classical.em _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
end GapTheories2.Proofs
