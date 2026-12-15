import GapUnblockQA5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA5.Proofs
open GapUnblockQA5 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; rename_i h; exact ⟨⟨h, inferInstance⟩, h, inferInstance⟩, by
  unfold claim0; intros; exact Representation.char_mul_comm _ _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i G _ _ r _ _ h; let := Fintype.ofFinite G; rw [← QArep_apply _ h]; exact Representation.norm_self_apply _ _ _⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro K _ _ _ _ _ G _ _ _ _ h; refine ⟨⟨⊤, rfl⟩, fun hc => ?_⟩; have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).1 (by simpa [charOn] using hc)
  have e : IsUnit ((Nat.card G : ℕ) : K) := (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit
  exact ⟨⟨h, e⟩, h, e⟩, by
  unfold claim2; intros; rfl⟩

end GapUnblockQA5.Proofs
