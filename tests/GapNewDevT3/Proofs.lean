import GapNewDevT3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNewDevT3.Proofs
open GapNewDevT3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨B, rfl⟩ := h; exact B.linearIndependent⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i i c hc h; obtain ⟨B, rfl⟩ := h; subst hc; rw [TBasisAt_coe]; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i i c hc h; obtain ⟨B, rfl⟩ := h; subst hc; rw [TBasisAt_coe]; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i d hd h; obtain ⟨B, rfl⟩ := h; subst hd; rw [TBasisAt_coe]; exact B.det_self⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i i h; obtain ⟨B, rfl⟩ := h; exact B.orthonormal.1 i⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨B, rfl⟩ := h; rw [TBasisAt_coe]; exact (ZSpan.mem_fundamentalDomain B).mpr fun i => by simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i x h; obtain ⟨B, rfl⟩ := h; rw [TBasisAt_coe, TBasisAt_coe]; exact ZSpan.fract_mem_fundamentalDomain B x⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i x a ha c hc h; obtain ⟨B, rfl⟩ := h; subst ha; subst hc; rw [TBasisAt_coe, TBasisAt_coe, ZSpan.fract_apply]; abel⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨B, rfl⟩ := h; rw [TBasisAt_coe, Module.Basis.coe_parallelepiped, parallelepiped_basis_eq]; simp⟩
end GapNewDevT3.Proofs
