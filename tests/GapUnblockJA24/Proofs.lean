import GapUnblockJA24.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA24.Proofs
open GapUnblockJA24 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ M _ _ p n hn m r; exact ⟨hn, fun _ => ⟨hn, hn⟩⟩, by
  unfold claim0; rintro R _ M _ _ p n - m r rfl; exact PolynomialModule.eval_single _ _ _⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ M _ _ p n hn m; exact ⟨hn, fun _ => hn⟩, by
  unfold claim1; rintro R _ M _ _ p n - m rfl; simp [PolynomialModule.coeff_single]⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ M _ _ p q f r rfl; exact PolynomialModule.comp_eval _ _ _⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ M _ _ N _ _ _ _ f hf _ _ _; exact ⟨hf.mk' f, rfl⟩, by
  unfold claim3; rintro R _ M _ _ N _ _ p q f hf r m ⟨rfl, rfl⟩
  have h : ∃ φ : M →ₗ[R] N, ⇑φ = f := ⟨hf.mk' f, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec]; simpa using PolynomialModule.eval_map (M := M) R h.choose p r⟩

end GapUnblockJA24.Proofs
