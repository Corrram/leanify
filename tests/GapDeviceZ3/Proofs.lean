import GapDeviceZ3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ3.Proofs
open GapDeviceZ3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; obtain ⟨K, rfl⟩ := ‹ZIsAddSubgroupOf _›; simp only [ZSubOf_coe, AddSubgroup.relIndex_self, Nat.cast_one]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i hf t x hx; obtain ⟨φ, rfl⟩ := hf; have h : ∃ ψ : _ →+* _, ⇑ψ = ⇑φ := ⟨φ, rfl⟩; rw [dite_eq_left h, ZSubOf_coe, show h.choose = φ from DFunLike.coe_injective h.choose_spec]; exact Ideal.mem_map_of_mem _ hx⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨⟨K, rfl⟩, -⟩ := h; exact K.one_mem⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp [*]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hS h; exact (hS _ _).mpr ⟨‹_›, ‹_›, h⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact ⟨F, rfl, Filter.isBoundedUnder_of ⟨1, ‹_›⟩⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact ⟨F, rfl, Filter.isBoundedUnder_of ⟨0, ‹_›⟩⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i hy f hf; obtain ⟨⟨F, rfl⟩, G, hG, hne⟩ := hy; obtain rfl := Filter.filter_eq hG; exact ⟨G, rfl, Filter.isCoboundedUnder_le_of_le G (x := 0) hf⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact ⟨F, rfl, Filter.Eventually.of_forall ‹_›⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; exact ⟨F, rfl, Filter.Eventually.of_forall ‹_›⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i f c h; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; refine ⟨F, rfl, ?_⟩; have : f = fun _ => c := funext h; subst this; exact Filter.EventuallyConst.const c⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i a A hA h; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; have : A = Set.Iic a := Set.ext hA; subst this; exact ⟨F, rfl, a, h⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; obtain ⟨F, rfl⟩ := ‹ZIsFilterOf _›; obtain ⟨G, hG, hc⟩ := ‹ZClusterPtOf _ _›; exact ⟨G, hG, hc.neBot.mono inf_le_right⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; obtain ⟨G, hG, hc⟩ := ‹ZCauchyOf _›; exact ⟨G, hG, hc.1⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; exact Filter.mem_generate_of_mem ‹_›⟩

end GapDeviceZ3.Proofs
