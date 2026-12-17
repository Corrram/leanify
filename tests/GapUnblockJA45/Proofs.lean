import GapUnblockJA45.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA45.Proofs
open GapUnblockJA45 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; assumption, by
  unfold claim0; rintro R _ _ ⟨N, rfl⟩ x hx
  have h : ∃ L : Submonoid R, (L : Set R) = N := ⟨N, rfl⟩
  have e : h.choose = N := SetLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hx; exact Submonoid.mem_saturation_iff.1 hx⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; rintro R _ _ ⟨N, rfl⟩ x h1 hx
  have h : ∃ L : Submonoid R, (L : Set R) = N := ⟨N, rfl⟩
  have e : h.choose = N := SetLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hx; obtain ⟨y, hy⟩ := Submonoid.mem_saturation_iff.1 hx
  have := (h1 _).1 hy; exact ⟨trivial, y, trivial, this, by rw [mul_comm]; exact this⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; rintro R _ _ ⟨N, rfl⟩ x hx
  have h : ∃ L : AddSubmonoid R, (L : Set R) = N := ⟨N, rfl⟩
  have e : h.choose = N := SetLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e]; exact AddSubmonoid.mem_saturation_iff.2 ⟨x, by simp⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; assumption, by
  unfold claim3; rintro K _ _ ⟨P, rfl⟩ t
  have := SetLike.ext_iff.1 (RingPreordering.support_eq_bot P) t
  rw [Ideal.mem_bot] at this; exact this⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ _ ⟨P, rfl⟩ h; have : HasMemOrNegMem P := ⟨fun a => h a⟩; exact ⟨P, rfl, inferInstance⟩⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; assumption, by
  unfold claim5; rintro R _ _ - I hI ⟨P, rfl, h⟩
  have e : ∀ p, p ∈ I ↔ p ∈ P.support := hI
  refine ⟨⟨P.support.toAddSubgroup, Set.ext fun p => (e p).symm⟩, fun _ _ => trivial, fun s _ a ha => ?_⟩
  have := (e _).2 (P.support.mul_mem_left s ((e a).1 ha)); exact ⟨this, by rwa [mul_comm]⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro R _ y ⟨P, h, -⟩ z s; exact ⟨⟨⟨P, h⟩, fun _ => ⟨P, h⟩⟩, fun _ => ⟨P, h⟩⟩, by
  unfold claim6; rintro R _ _ ⟨P, rfl, h, -, hp⟩ a b ⟨hab, ha⟩
  exact (hp.mem_or_mem (x := a) (y := b) hab).resolve_left ha⟩

end GapUnblockJA45.Proofs
