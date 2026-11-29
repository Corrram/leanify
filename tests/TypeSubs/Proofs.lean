import TypeSubs.Article
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! # Proofs of the claims of `article.tex`

A subgroup of the article is a set that is the set of a `Subgroup` of Mathlib: a proof takes
that subgroup out of the hypothesis (`obtain ⟨K, rfl⟩ := h`) and uses Mathlib's lemmas about
it. Of the whole type, the article's `normal subgroup`, `ideal` and `unit` are Mathlib's
(`isNormalIn_univ`, `isIdealOf_univ`, `isUnitIn_univ`).

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeSubs.Proofs
open TypeSubs Leanify.Types

theorem center_eq (G : Type) [Group G] : ((Subgroup.center G : Subgroup G) : Set G) = centerOf Set.univ := by
  ext z
  simp [centerOf, Subgroup.mem_center_iff]

theorem proof0 : obligation0 := ⟨True.intro, fun G _ H hH => by
  obtain ⟨K, rfl⟩ := hH
  exact isNormalIn_univ.mpr ⟨K, inferInstance, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, fun G _ H hH K hK => by
  obtain ⟨A, rfl⟩ := hH
  obtain ⟨B, rfl⟩ := hK
  exact ⟨A ⊓ B, rfl⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ h => h.1⟩
theorem proof3 : obligation3 := ⟨True.intro, fun G _ H hH N hN => by
  obtain ⟨A, rfl⟩ := hH
  obtain ⟨⟨B, rfl⟩, -, hB⟩ := hN
  exact ⟨⟨A ⊓ B, rfl⟩, Set.inter_subset_left, fun k hk n hn =>
    ⟨A.mul_mem (A.mul_mem hk hn.1) (A.inv_mem hk), hB k (Set.mem_univ k) n hn.2⟩⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, fun G _ H hH => by
  obtain ⟨K, rfl⟩ := hH
  exact K.one_mem⟩
theorem proof5 : obligation5 := ⟨True.intro, fun G _ H hH g hg => by
  obtain ⟨K, rfl⟩ := hH
  exact K.inv_mem hg⟩
theorem proof6 : obligation6 := ⟨True.intro, fun G _ =>
  isNormalIn_univ.mpr ⟨Subgroup.center G, inferInstance, center_eq G⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, fun G _ => ⟨Subgroup.center G, center_eq G⟩⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ S => ⟨Subgroup.closure S, rfl⟩⟩
theorem proof9 : obligation9 := ⟨fun _ _ _ _ hH => ⟨⟨⊤, Subgroup.coe_top⟩, hH⟩, fun G _ _ H hH => by
  obtain ⟨K, rfl⟩ := hH
  have e : (K : Set G).ncard = Nat.card K := (Nat.card_coe_set_eq (K : Set G)).symm
  simp only [cardOf, indexIn, Subgroup.closure_eq, Subgroup.closure_univ, Subgroup.relIndex_top_right,
    Set.ncard_univ, e]
  exact_mod_cast K.index_mul_card.symm⟩
theorem proof10 : obligation10 := ⟨True.intro, fun _ _ _ H _ => Set.toFinite H⟩
theorem proof11 : obligation11 := ⟨True.intro, fun G _ _ g => by
  obtain ⟨m, hm⟩ := orderOf_dvd_natCard g
  refine ⟨⟨orderOf g, by simp [orderOfElt]⟩, ⟨Nat.card G, by simp [cardOf, Set.ncard_univ]⟩,
    (m : ℝ), ⟨m, by simp⟩, ?_⟩
  simp only [cardOf, orderOfElt, Set.ncard_univ]
  exact_mod_cast hm⟩
theorem proof12 : obligation12 :=
  ⟨fun n hn G _ h _ => by
      have : Leanify.Prelude.isNat n := ⟨Nat.card G, by rw [← h]; simp [cardOf, Set.ncard_univ]⟩
      exact ⟨this, this⟩,
    fun n _ G _ h g => by
      have e : ⌊n⌋₊ = Nat.card G := by rw [← h]; simp [cardOf, Set.ncard_univ]
      rw [e]
      exact pow_card_eq_one'⟩
theorem proof13 : obligation13 := ⟨True.intro, fun G _ H h => by
  obtain ⟨⟨K, rfl⟩, h⟩ := h
  refine isNormalIn_univ.mpr ⟨K, Subgroup.normal_of_index_eq_two ?_, rfl⟩
  simp only [indexIn, Subgroup.closure_eq, Subgroup.closure_univ, Subgroup.relIndex_top_right] at h
  exact_mod_cast h⟩
theorem proof14 : obligation14 := ⟨True.intro, fun G _ g h => by
  have h2 : orderOf g = 2 := by
    simp only [orderOfElt] at h
    exact_mod_cast h
  have := pow_orderOf_eq_one g
  rw [h2, sq] at this
  exact eq_inv_of_mul_eq_one_left this⟩
theorem proof15 : obligation15 := ⟨True.intro, fun G _ _ H hH => by
  obtain ⟨K, rfl⟩ := hH
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic K)
  refine ⟨(g : G), ?_⟩
  have h := congrArg (Subgroup.map K.subtype) hg
  rw [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact congrArg _ h⟩
theorem proof16 : obligation16 := ⟨True.intro, fun G _ h => by
  simpa only [not_forall] using h⟩
theorem proof17 : obligation17 := ⟨True.intro, fun G _ g h => by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]⟩
theorem proof18 : obligation18 := ⟨True.intro, fun G _ H _ φ hφ => by
  obtain ⟨ψ, rfl⟩ := hφ
  exact isNormalIn_univ.mpr ⟨ψ.ker, inferInstance, by ext x; simp [kerOf, MonoidHom.mem_ker]⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, fun G _ H _ φ hφ => by
  obtain ⟨ψ, rfl⟩ := hφ
  exact ⟨ψ.range, MonoidHom.coe_range ψ⟩⟩
theorem proof20 : obligation20 := ⟨True.intro, fun _ _ _ h => h.1⟩
theorem proof21 : obligation21 := ⟨True.intro, fun R _ M h => by
  obtain ⟨hI, hne, hmax⟩ := h
  obtain ⟨J, rfl⟩ := isIdealOf_univ.mp hI
  have hJ : J.IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨fun h => hne (by rw [h]; rfl), fun K hK => ?_⟩
    rcases hmax K (isIdealOf_univ.mpr ⟨K, rfl⟩) (SetLike.coe_subset_coe.mpr hK.le) with h | h
    · exact absurd (SetLike.coe_injective h) hK.ne'
    · exact SetLike.coe_injective (by rw [h]; rfl)
  exact ⟨hI, hne, fun a _ b _ hab => hJ.isPrime.mem_or_mem hab⟩⟩
theorem proof22 : obligation22 := ⟨True.intro, fun R _ I hI J hJ => by
  obtain ⟨A, rfl⟩ := isIdealOf_univ.mp hI
  obtain ⟨B, rfl⟩ := isIdealOf_univ.mp hJ
  exact isIdealOf_univ.mpr ⟨A ⊓ B, rfl⟩⟩
theorem proof23 : obligation23 := ⟨True.intro, fun R _ S hS I hI => by
  obtain ⟨T, rfl⟩ := hS
  obtain ⟨⟨A, rfl⟩, -, hA⟩ := hI
  exact ⟨⟨A ⊓ T.toAddSubgroup, rfl⟩, Set.inter_subset_right, fun s hs a ha =>
    ⟨⟨(hA s (Set.mem_univ s) a ha.1).1, T.mul_mem hs ha.2⟩,
      ⟨(hA s (Set.mem_univ s) a ha.1).2, T.mul_mem ha.2 hs⟩⟩⟩⟩
theorem proof24 : obligation24 := ⟨True.intro, fun R _ S _ f hf => by
  obtain ⟨ψ, rfl⟩ := hf
  exact isIdealOf_univ.mpr ⟨RingHom.ker ψ, by ext x; simp [kerZero, RingHom.mem_ker]⟩⟩
theorem proof25 : obligation25 := ⟨True.intro, fun R _ S hS => by
  obtain ⟨T, rfl⟩ := hS
  exact T.one_mem⟩
theorem proof26 : obligation26 := ⟨True.intro, fun _ _ x hx => IsUnit.mk0 x hx⟩
theorem proof27 : obligation27 := ⟨True.intro, fun _ _ x hx => isUnitIn_univ.mpr (IsUnit.mk0 x hx)⟩
theorem proof28 : obligation28 := ⟨True.intro, fun _ _ _ hu _ hv =>
  isUnitIn_univ.mpr ((isUnitIn_univ.mp hu).mul (isUnitIn_univ.mp hv))⟩
theorem proof29 : obligation29 := ⟨True.intro, fun _ _ _ h => h.isUnit_one_add⟩
theorem proof30 : obligation30 := ⟨True.intro, fun R _ e h => by
  simp only [mul_sub, sub_mul, one_mul, mul_one, h]
  abel⟩
theorem proof31 : obligation31 := ⟨True.intro, fun _ _ _ h _ =>
  ⟨h.1, fun hall => Set.infinite_univ (h.2.subset fun g _ => hall g)⟩⟩

end TypeSubs.Proofs
