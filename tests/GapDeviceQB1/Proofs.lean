import GapDeviceQB1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQB1.Proofs
open GapDeviceQB1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i hq; obtain ⟨q, hqs, hqp, hq⟩ := hq; exact ⟨q, hqs, hqp, (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp hq).1⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i hq; obtain ⟨q, hqs, hqp, hq⟩ := hq; exact ⟨q, hqs, hqp, (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp hq).2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro _ _ _ _ _ _ _ _ _ h t ht; obtain ⟨N₂, rfl, N₁, rfl, h⟩ := h; exact h.1 ht⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro _ _ _ _ _ _ _ _ h; obtain ⟨I, hI, N, rfl, h⟩ := h; exact ⟨I, hI, h.toIsPrime⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact h.top⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact Submodule.zero_mem _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact Submodule.zero_mem _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact Submodule.add_mem _ h h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; show _ • _ = _ • _; rfl⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; exact Submodule.zero_mem _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; exact Submonoid.mul_mem _ h.1 h.2⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; exact Submonoid.mul_mem _ h.1 h.2⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; exact Submodule.add_mem _ h.1 h.2⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i h; exact Submodule.add_mem _ h.1 h.2⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; exact Filter.univ_mem⟩

end GapDeviceQB1.Proofs
