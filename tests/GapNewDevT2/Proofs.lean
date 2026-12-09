import GapNewDevT2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNewDevT2.Proofs
open GapNewDevT2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i f hf N hN M hM x h; obtain ⟨φ, rfl⟩ := hf; refine ⟨N, M, hN, hM, φ, fun t ht => h _ ⟨t, ht, rfl⟩, rfl, rfl, rfl, ?_⟩; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i f hf P hP Q hQ x h; obtain ⟨φ, rfl⟩ : ∃ φ : _ →ₗ[_] _, ⇑φ = f := ⟨IsLinearMap.mk' f hf, rfl⟩; obtain ⟨p, rfl⟩ := hP; obtain ⟨q, rfl⟩ := hQ; refine ⟨p, q, φ, fun t ht => h _ ⟨t, ht, rfl⟩, rfl, rfl, rfl, ?_⟩; rw [Submodule.mapQ_apply]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i s s' f x h; exact ⟨s.iseqv, s'.iseqv, h, rfl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i f hf I J x h; obtain ⟨φ, rfl⟩ := hf; refine ⟨I.toAddSubgroup, J.toAddSubgroup, inferInstance, inferInstance, φ.toAddMonoidHom, fun t ht => h _ ⟨t, ht, rfl⟩, rfl, rfl, rfl, ?_⟩; rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i H S x y hy h; subst hy; split; exact Subtype.mem _; rename_i h2; exact (h2 ⟨H, rfl, h⟩).elim⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i I S x y hy h; subst hy; split; exact Subtype.mem _; rename_i h2; exact (h2 ⟨I.toAddSubgroup, rfl, h⟩).elim⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; exact Nat.cast_nonneg _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; exact Nat.cast_nonneg _⟩

end GapNewDevT2.Proofs
