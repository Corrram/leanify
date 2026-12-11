import GapDeviceZ12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ12.Proofs
open GapDeviceZ12 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨Q, hQ, h⟩ := h; exact ⟨Q, hQ, h.1.1⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; apply ZOneMem⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; apply ZZeroMem⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact ⟨_, rfl, Subgroup.Normal.isSubnormal ‹_›⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; obtain ⟨K, hK, h⟩ := h; exact ⟨K, hK, AddSubgroup.Normal.isSubnormal h⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; apply ZZeroMem⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨Q, hQ, h⟩ := h; exact ⟨Q, hQ, h.toIsWeaklyEisensteinAt⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i hz; apply (hz 0).mpr; show (0 : _) ∈ Leanify.Types.ZPNilradicalOf _; apply ZZeroMem⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; exact (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp h).1⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; exact (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp h).2⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; apply ZOneMem⟩

end GapDeviceZ12.Proofs
