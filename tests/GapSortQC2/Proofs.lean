import GapSortQC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC2.Proofs
open GapSortQC2 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact ⟨3, by norm_num⟩, by
  unfold claim0; intro x h; subst h; exact Cardinal.natCast_lt_aleph0⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact ⟨0, by norm_num⟩, by
  unfold claim1; intro a h; subst h; rw [Nat.floor_zero, Nat.cast_zero, Cardinal.aleph_zero]; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro a b h k l e; obtain ⟨rfl, rfl⟩ := e; exact Cardinal.preBeth_strictMono h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro c h; exact h.not_isRegular⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; exact ⟨0, by norm_num⟩, by
  unfold claim4; intro c d e h1 h; subst h; simp⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨rfl, rfl⟩, by
  unfold claim5; intro K _ L _ _ c d e; obtain ⟨rfl, rfl⟩ := e; exact (ciSup_le' fun s => Cardinal.mk_set_le _).trans (Cardinal.mk_univ (α := L)).ge⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; exact ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, by
  unfold claim6; intro K _ L _ _ c d e; exact mul_comm c d⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro L _ A K h; have e : K = (Subfield.closure A : Set L) := Set.ext h; exact ⟨⟨⟨_, e.symm⟩, ⟨_, e.symm⟩⟩, 1, by norm_num⟩, by
  unfold claim7; intro L _ A K h; rw [Subfield.relrank_self]; simp⟩

end GapSortQC2.Proofs
