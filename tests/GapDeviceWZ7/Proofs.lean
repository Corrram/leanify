import GapDeviceWZ7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ7.Proofs
open GapDeviceWZ7 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro K _ V _ _ I _ _ s hv t h; exact ⟨hv, h⟩, by
  unfold claim0; intro K _ V _ _ I _ _ s hv t h; rw [dite_eq_left ⟨hv, h⟩]; exact ⟨_, rfl⟩⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intros; rename_i h; rw [dite_eq_left h]; exact map_zero _⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intro R _ M _ _ I _ _ v hv x i; obtain ⟨β, rfl⟩ := hv
  have hb : ∃ b : Module.Basis I R M, ⇑b = ⇑β := ⟨β, rfl⟩
  have e : hb.choose = β := DFunLike.coe_injective hb.choose_spec
  rw [dite_eq_left hb]; unfold TBasisAt; rw [dite_eq_left hb, e, Module.Basis.toDualFlip_apply, Module.Basis.toDual_apply_right]⟩
end GapDeviceWZ7.Proofs
