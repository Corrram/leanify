import TypeSubs.Article
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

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

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ H => isNormalIn_univ.mpr ⟨H, inferInstance, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ H K => ⟨H ⊓ K, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, fun _ _ N _ => ⟨N, rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ H N hN =>
  ⟨⟨H ⊓ N, rfl⟩, Set.inter_subset_left, fun k hk n hn =>
    ⟨H.mul_mem (H.mul_mem hk hn.1) (H.inv_mem hk), hN.conj_mem n hn.2 k⟩⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ H => H.one_mem⟩

theorem proof5 : obligation5 := ⟨True.intro, fun _ _ H _ hg => H.inv_mem hg⟩

theorem proof6 : obligation6 := ⟨True.intro, fun G _ =>
  isNormalIn_univ.mpr ⟨Subgroup.center G, inferInstance, center_eq G⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, fun G _ => ⟨Subgroup.center G, center_eq G⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, fun _ _ S => ⟨Subgroup.closure S, rfl⟩⟩

theorem proof9 : obligation9 := ⟨fun _ _ _ K => ⟨⟨⊤, Subgroup.coe_top⟩, ⟨K, rfl⟩⟩, fun G _ _ K => by
  have e : (K : Set G).ncard = Nat.card K := (Nat.card_coe_set_eq (K : Set G)).symm
  simp only [cardOf, indexIn, Subgroup.closure_eq, Subgroup.closure_univ, Subgroup.relIndex_top_right,
    Set.ncard_univ, e]
  exact_mod_cast K.index_mul_card.symm⟩

theorem proof10 : obligation10 := ⟨True.intro, fun G _ _ H => (H : Set G).toFinite⟩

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

theorem proof13 : obligation13 := ⟨True.intro, fun G _ K h => by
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

theorem proof15 : obligation15 := by
  have int_neg : ∀ n : ℝ, Leanify.Prelude.isInt n → Leanify.Prelude.isInt (-n) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, by push_cast; rfl⟩
  refine ⟨fun _ _ _ n hn => ⟨int_neg n hn, hn⟩, fun G _ g n hn => ?_⟩
  obtain ⟨k, rfl⟩ := hn
  have e : -(k : ℝ) = ((-k : ℤ) : ℝ) := by push_cast; rfl
  simp only [VZpowOf]
  rw [e, Int.floor_intCast, Int.floor_intCast, zpow_neg]

theorem proof16 : obligation16 := ⟨True.intro, fun G _ _ K => by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic K)
  refine ⟨(g : G), ?_⟩
  have h := congrArg (Subgroup.map K.subtype) hg
  rw [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact congrArg _ h⟩

theorem proof17 : obligation17 := ⟨True.intro, fun G _ h => by
  simpa only [not_forall] using h⟩

theorem proof18 : obligation18 := ⟨True.intro, fun G _ g h => by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]⟩

theorem proof19 : obligation19 := ⟨True.intro, fun G _ H _ φ hφ => by
  obtain ⟨ψ, rfl⟩ := hφ
  exact isNormalIn_univ.mpr ⟨ψ.ker, inferInstance, by ext x; simp [kerOf, MonoidHom.mem_ker]⟩⟩

theorem proof20 : obligation20 := ⟨True.intro, fun G _ H _ φ hφ => by
  obtain ⟨ψ, rfl⟩ := hφ
  exact ⟨ψ.range, MonoidHom.coe_range ψ⟩⟩

end TypeSubs.Proofs
