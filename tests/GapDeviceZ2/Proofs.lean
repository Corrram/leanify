import GapDeviceZ2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ2.Proofs
open GapDeviceZ2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; obtain ⟨K, rfl⟩ := ‹ZIsAddSubgroupOf _›; exact K.add_mem ‹_› ‹_›⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; obtain ⟨K, rfl⟩ := ‹ZIsSubmonoidOf _›; exact K.one_mem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact AddSubgroup.subset_closure ‹_›⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i a; exact (AddSubgroup.zmultiples a).add_mem (AddSubgroup.mem_zmultiples a) (AddSubgroup.mem_zmultiples a)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact Submonoid.subset_closure ‹_›⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; apply ZZeroMem⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact Algebra.subset_adjoin ‹_›⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact IntermediateField.subset_adjoin _ _ ‹_›⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; apply ZOneMem⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; apply ZZeroMem⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; apply ZOneMem⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; apply ZZeroMem⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; obtain ⟨K, rfl⟩ := ‹ZIsAddSubgroupOf _›; exact ⟨K, rfl, inferInstance⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact ⟨_, rfl, IsNoetherian.noetherian _⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; exact ⟨_, rfl, inferInstance⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; obtain ⟨K, rfl⟩ := ‹ZIsSubmonoidOf _›; exact ⟨K, rfl, ⟨inferInstance⟩⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

end GapDeviceZ2.Proofs
