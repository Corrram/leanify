import GapDeviceZ1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ1.Proofs
open GapDeviceZ1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; obtain ⟨U, hU⟩ := ‹ZIsUltrafilterOf _›; exact ⟨U, hU, U.neBot⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact Filter.inter_mem h.1 h.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact Filter.inter_mem h.2 h.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; obtain ⟨F, hF⟩ := ‹ZIsFilterOf _›; exact ⟨F, hF, Filter.EventuallyEq.refl _ _⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; obtain ⟨F, hF, h⟩ := ‹ZFilterEventuallyEqOf _ _ _›; exact ⟨F, hF, h.le⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; obtain ⟨F, hF⟩ := ‹ZIsFilterOf _›; exact ⟨F, hF, Filter.EventuallyEq.refl _ _⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; obtain ⟨F, hF⟩ := ‹ZIsFilterOf _›; exact ⟨F, hF, Filter.Eventually.of_forall ‹_›⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i hy z hz; obtain ⟨⟨F, rfl⟩, G, hG, hne⟩ := hy; obtain rfl := Filter.filter_eq hG; exact ⟨G, rfl, Filter.Eventually.frequently hz⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; simp only [ZFilOf_sets]; exact Filter.mem_map.mpr ‹_›⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; obtain ⟨G, rfl⟩ := ‹ZIsFilterOf _›; simp only [ZFilOf_sets]; exact Filter.preimage_mem_comap ‹_›⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i a A hA; have : A = Set.Iic a := Set.ext hA; subst this; exact Filter.Iic_mem_atBot a⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; exact Set.Finite.compl_mem_cofinite ‹_›⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact IsCompact.compl_mem_cocompact ‹_›⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact Bornology.isBounded_def.mp ‹_›⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; exact (IsOpen.mem_nhdsSet h.1).mpr h.2⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; exact refl_mem_uniformity ‹_›⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

end GapDeviceZ1.Proofs
