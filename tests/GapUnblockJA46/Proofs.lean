import GapUnblockJA46.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA46.Proofs
open GapUnblockJA46 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro A _ _ ⟨G, rfl, hG⟩ _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩ _ ⟨⟨N, rfl⟩, -, hL⟩ h
  let L : Ideal A := { N with smul_mem' := fun c x hx => (hL c trivial x hx).1 }
  refine ⟨L, hG.gabriel_closed L ⟨J, hJ, fun b hb => Order.PFilter.mem_of_le (fun a ha => ?_) hI⟩, rfl⟩
  exact Submodule.mem_colon_singleton.2 (h a ha b hb)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro A _ F - M _ _ m n ⟨⟨G, rfl, I, hI, hm⟩, G₂, h, J, hJ, hn⟩
  have hG : ∀ {G₁ G₂ : IdealFilter A}, {S : Set A | ∃ I ∈ G₁, (I : Set A) = S} = {S | ∃ I ∈ G₂, (I : Set A) = S} → G₁ = G₂ := by
    intro G₁ G₂ h; apply SetLike.ext; intro I; constructor <;> intro hI
    · obtain ⟨J, hJ, e⟩ := (Set.ext_iff.1 h I).1 ⟨I, hI, rfl⟩; rwa [← SetLike.coe_injective e]
    · obtain ⟨J, hJ, e⟩ := (Set.ext_iff.1 h I).2 ⟨I, hI, rfl⟩; rwa [← SetLike.coe_injective e]
  obtain rfl := hG h
  exact ⟨G, rfl, I ⊓ J, Order.PFilter.inf_mem hI hJ, fun a ha => by rw [smul_add, hm a ha.1, hn a ha.2, add_zero]⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro A _ F - M _ _ a m ⟨⟨G, rfl, hu⟩, G₂, h, I, hI, hm⟩
  have hG : ∀ {G₁ G₂ : IdealFilter A}, {S : Set A | ∃ I ∈ G₁, (I : Set A) = S} = {S | ∃ I ∈ G₂, (I : Set A) = S} → G₁ = G₂ := by
    intro G₁ G₂ h; apply SetLike.ext; intro I; constructor <;> intro hI
    · obtain ⟨J, hJ, e⟩ := (Set.ext_iff.1 h I).1 ⟨I, hI, rfl⟩; rwa [← SetLike.coe_injective e]
    · obtain ⟨J, hJ, e⟩ := (Set.ext_iff.1 h I).2 ⟨I, hI, rfl⟩; rwa [← SetLike.coe_injective e]
  obtain rfl := hG h
  refine ⟨G, rfl, _, hu.colon_mem hI a, fun b hb => ?_⟩
  rw [smul_smul]; exact hm _ (by simpa [Submodule.mem_colon] using hb)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ A x hx
  obtain ⟨b, a, ha, h⟩ := SemigroupIdeal.mem_closure''.1 hx; exact ⟨b, a, ha, h.symm⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro M _ A _ ⟨I, rfl⟩ J hJ h b hb; exact SemigroupIdeal.closure_le.2 h ((hJ b).1 hb)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro M _ z h; exact ⟨_, rfl, SemigroupIdeal.fg_iff.2 ⟨h.toFinset, by simp⟩⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro M _ A x hx
  obtain ⟨b, a, ha, h⟩ := AddSemigroupIdeal.mem_closure''.1 hx; exact ⟨b, a, ha, h.symm⟩⟩

end GapUnblockJA46.Proofs
