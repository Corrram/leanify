import GapUnblockJA55.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA55.Proofs
open GapUnblockJA55 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ M _ _ z s hs; exact ⟨⟨z, rfl⟩, hs⟩, by
  unfold claim0; intro R _ M _ _ I N hN
  have hS : ∃ L : Submodule R M, (L : Set M) = N := hN
  have h : (∃ J : Ideal R, (J : Set R) = I) ∧ ∃ L : Submodule R M, (L : Set M) = N := ⟨⟨I, rfl⟩, hS⟩
  have e : h.1.choose = I := SetLike.coe_injective h.1.choose_spec
  refine ⟨I, I.stableFiltration h.2.choose, rfl, fun n => ?_, I.stableFiltration_stable _⟩
  beta_reduce; rw [dite_eq_left h, e, Nat.floor_natCast]; rfl⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro R _ M _ _ z s t ht _ ⟨n, rfl⟩ b; exact ⟨⟨n, rfl⟩, fun _ _ => ⟨n + 1, by push_cast; rfl⟩⟩, by
  unfold claim1; rintro R _ I M _ _ N a ha _ ⟨k, rfl⟩ m hm ⟨J, F, hJ, hF⟩
  obtain rfl : J = I := SetLike.coe_injective hJ
  have h : a • m ∈ F.N (k + 1) := F.smul_le k (Submodule.smul_mem_smul ha ((Set.ext_iff.1 (hF k) m).2 hm))
  have := (Set.ext_iff.1 (hF (k + 1)) _).1 h; push_cast at this; exact this⟩

end GapUnblockJA55.Proofs
