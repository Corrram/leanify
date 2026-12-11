import GapDeviceQB4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQB4.Proofs
open GapDeviceQB4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact Submonoid.one_mem _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact Submonoid.one_mem _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact Submonoid.one_mem _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; apply Algebra.elemental.self_mem⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; apply NonUnitalAlgebra.elemental.self_mem⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro _ _ _ _ _ _ hB _ hM; obtain ⟨K, rfl⟩ := hB; obtain ⟨⟨N, rfl⟩, hNK⟩ := hM; exact ⟨K, N, rfl, rfl, fun x hx => hNK x hx⟩, by
  unfold claim9; intro _ _ _ _ _ _ hB _ hM; obtain ⟨K, rfl⟩ := hB; obtain ⟨⟨N, rfl⟩, hNK⟩ := hM; split <;> rename_i h <;> first | exact Subalgebra.one_mem _ | exact absurd ⟨K, N, rfl, rfl, fun x hx => hNK x hx⟩ h⟩

end GapDeviceQB4.Proofs
