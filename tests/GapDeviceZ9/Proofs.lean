import GapDeviceZ9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ9.Proofs
open GapDeviceZ9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact IsLindelof.compl_mem_coLindelof (IsCompact.isLindelof ‹_›)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; obtain ⟨F, hF, h⟩ := ‹ZIsMaxFilterRealOf _ _ _›; exact ⟨F, hF, h.isExtr⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; obtain ⟨F, hF, h⟩ := ‹ZZeroAtFilterRealOf _ _›; exact ⟨F, hF, h.boundedAtFilter⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; obtain ⟨F, hF, h⟩ := ‹ZFilterHasCountableBasisOf _ _ _›; exact ⟨F, hF, h.toHasBasis⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; obtain ⟨F, hF, h⟩ := ‹ZTendstoUniformlyOf _ _ _›; exact ⟨F, hF, h.tendstoLocallyUniformly⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact Nat.cast_nonneg _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact Nat.cast_nonneg _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; exact Nat.cast_nonneg _⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; apply ZZeroMem⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; apply ZOneMem⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; apply ZZeroMem⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; apply ZZeroMem⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; apply ZZeroMem⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; apply ZOneMem⟩

end GapDeviceZ9.Proofs
