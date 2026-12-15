import GapSortQC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC1.Proofs
open GapSortQC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X A k l h; obtain ⟨h, rfl⟩ := h; exact hasCardinalLT_iff_cardinal_mk_lt _ _ |>.1 h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro a b h k l e; obtain ⟨rfl, rfl⟩ := e; exact Ordinal.card_le_card h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro a k l e; obtain ⟨rfl, rfl⟩ := e; exact Cardinal.preAleph_le_aleph a⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro x; exact ⟨⟨3, by norm_num⟩, fun h => by subst h; simp [QCAlephZeroOf]⟩, by
  unfold claim3; intro x h; subst h; simp⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro I k j l e; subst e; exact Cardinal.le_sum k j⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I k l m n h e; obtain ⟨rfl, rfl⟩ := e; exact Cardinal.sum_lt_prod k l h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro c d h; obtain ⟨h1, h2, h⟩ := h; have := Fact.mk h1; have := Fact.mk h2; exact h.lt⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro R _ M _ _ N hN c; have h : ∃ K : Submodule R M, (K : Set M) = N := by simpa [IsSubspace] using hN
  exact ⟨h, fun _ => h⟩, by
  unfold claim7; intros; subst_vars; rfl⟩

end GapSortQC1.Proofs
