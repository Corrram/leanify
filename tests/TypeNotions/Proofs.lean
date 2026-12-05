import TypeNotions.Article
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

Notions that the article defines for relations, operations, subsets and maps, sums and products over finite sets, sets of relations and of maps, and families of objects.
The proofs use Mathlib's lemmas about the structures that the statements name.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeNotions.Proofs
open TypeNotions Leanify.Types

/-! A notion that the article defines for a relation, an operation, a subset or a map, and
the words before a noun with its complement. -/

theorem defined0 : wellDefined0 := True.intro

theorem defined1 : wellDefined1 := True.intro

theorem defined2 : wellDefined2 := True.intro

theorem defined3 : wellDefined3 := True.intro

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ h x hx => h.2 ⟨x, hx⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, fun _ _ hs hn => ⟨hs, fun ⟨x, hx⟩ => hn x hx⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, fun _ _ h x => by rw [h x]; exact h x⟩

theorem proof3 : obligation3 := ⟨True.intro, fun _ _ hA _ hB x =>
  ⟨fun _ => Classical.byContradiction fun h => hB ⟨x, h⟩, fun _ => Classical.byContradiction fun h => hA ⟨x, h⟩⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, fun _ _ h => Classical.not_not.mp h⟩

theorem proof5 : obligation5 := ⟨True.intro, fun _ f h a b hab => by
  have := congrArg f hab
  rwa [h a, h b] at this⟩

theorem proof6 : obligation6 := ⟨True.intro, fun _ _ B => Set.toFinite B⟩

/-! The sum and the product over the elements of a finite set of elements of a type are
Mathlib's `∑ᶠ x ∈ A, f x` and `∏ᶠ x ∈ A, f x`: a proof turns them into sums over a `Finset`
(`finsum_mem_eq_finite_toFinset_sum`, `finsum_eq_sum_of_fintype`). A claim with one is
meaningful where the set is finite. What the result of a definition asks of its type (that
it is finite) is part of the notion, and a proof takes it out of the notion. -/

theorem defined4 : wellDefined4 := True.intro

theorem defined5 : wellDefined5 := fun _ _ _ _ _ _ _ => inferInstance

theorem defined6 : wellDefined6 := fun _ _ _ _ _ _ _ _ => ⟨inferInstance, Set.toFinite _⟩

theorem proof7 : obligation7 := ⟨fun _ _ y _ => ⟨Set.toFinite y, Set.toFinite _⟩, fun V _ A f => by
  have := Fintype.ofFinite V
  classical
  show ∑ᶠ x ∈ A, f x ≤ ∑ᶠ x ∈ (Set.univ : Set V), |f x|
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite A), finsum_mem_univ, finsum_eq_sum_of_fintype]
  calc ∑ i ∈ (Set.toFinite A).toFinset, f i ≤ ∑ i ∈ (Set.toFinite A).toFinset, |f i| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
    _ ≤ ∑ i, |f i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => abs_nonneg _⟩

theorem proof8 : obligation8 := ⟨fun _ _ h => h, fun V A hA => by
  show ∑ᶠ _x ∈ A, (1 : ℝ) = cardOf A
  rw [finsum_mem_eq_finite_toFinset_sum _ hA]
  simp [cardOf, Set.ncard_eq_toFinset_card A hA]⟩

theorem proof9 : obligation9 := ⟨fun _ _ h => h, fun V A _ => by
  show ∏ᶠ _x ∈ A, (1 : ℝ) = 1
  exact finprod_mem_one A⟩

theorem proof10 : obligation10 := ⟨fun _ _ _ _ _ => ⟨Set.toFinite _, fun _ => Set.toFinite _, Set.toFinite _⟩, fun X _ Y _ f => by
  show ∑ᶠ p ∈ (Set.univ : Set (X × Y)), f p = ∑ᶠ x ∈ (Set.univ : Set X), ∑ᶠ y ∈ (Set.univ : Set Y), f (x, y)
  simp only [finsum_mem_univ]
  exact finsum_curry f (Set.toFinite _)⟩

theorem proof11 : obligation11 := ⟨fun _ _ _ _ => ⟨Set.toFinite _, Set.toFinite _⟩, fun G _ _ f => by
  show ∑ᶠ g ∈ (Set.univ : Set G), f g = ∑ᶠ g ∈ (Set.univ : Set G), f g⁻¹
  simp only [finsum_mem_univ]
  exact (finsum_comp_equiv (Equiv.inv G)).symm⟩

theorem proof12 : obligation12 := ⟨fun _ _ _ _ _ _ => ⟨inferInstance, inferInstance⟩, fun _ _ _ h v w => ⟨h.1 v w, h.1 w v⟩⟩

theorem proof13 : obligation13 := ⟨fun _ _ _ _ _ _ => ⟨fun _ => inferInstance, Set.toFinite _⟩, fun V _ d _ r hr => by
  obtain ⟨_, _, _, _, h⟩ := hr.1
  have := Fintype.ofFinite V
  show ∑ᶠ v ∈ (Set.univ : Set V), cardOf {w | N r v w} = d * cardOf (Set.univ : Set V)
  simp only [finsum_mem_univ]
  rw [finsum_eq_sum_of_fintype]
  have h' : ∀ v : V, cardOf {w | N r v w} = d := h
  rw [Finset.sum_congr rfl fun v _ => h' v]
  simp [cardOf, Set.ncard_univ, Nat.card_eq_fintype_card, mul_comm]⟩

theorem proof14 : obligation14 := ⟨True.intro, fun V _ d _ r hr _ => by
  obtain ⟨_, _, _, _, h⟩ := hr.1
  refine ⟨inferInstance, hr.2, fun _ => 1, ⟨Classical.arbitrary V, one_ne_zero⟩, fun v => ?_⟩
  have h' : cardOf {w | N r v w} = d := h v
  show ∑ᶠ _w ∈ {w | N r v w}, (1 : ℝ) = d * 1
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), mul_one, ← h']
  simp [cardOf, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]⟩

theorem defined7 : wellDefined7 := fun _ _ _ => Set.toFinite _

theorem defined8 : wellDefined8 := fun _ _ _ => Set.toFinite _

theorem proof15 : obligation15 := ⟨True.intro, fun _ _ _ h => h⟩

/-! A set of relations or of maps on a finite type is finite (`Set.toFinite`: the type of the
relations is finite), and a set of them that the article describes by a condition is a subset
with fewer elements. A map on such a set is a map on its subtype. -/

theorem proof16 : obligation16 := ⟨True.intro, fun _ _ G _ => Set.toFinite G⟩

theorem proof17 : obligation17 := ⟨True.intro, fun _ _ h g hg => (h g).mp hg⟩

theorem proof18 : obligation18 := ⟨True.intro, fun _ _ G _ H hH => by
  show ((H.ncard : ℕ) : ℝ) ≤ ((G.ncard : ℕ) : ℝ)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun r hr => ((hH r).mp hr).1) (Set.toFinite G))⟩

theorem proof19 : obligation19 := ⟨fun _ _ _ _ _ => ⟨Set.toFinite _, Set.toFinite _⟩, fun V _ G _ g => by
  have := Fintype.ofFinite ↥G
  show ∑ᶠ r ∈ (Set.univ : Set ↥G), g r ≤ ∑ᶠ r ∈ (Set.univ : Set ↥G), |g r|
  simp only [finsum_mem_univ]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => le_abs_self _⟩

theorem proof20 : obligation20 := ⟨True.intro, fun _ _ _ _ G _ B hB _ => by
  show ((B.ncard : ℕ) : ℝ) ≤ ((G.ncard : ℕ) : ℝ)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard hB (Set.toFinite G))⟩

/-! The integers from one number to another: a condition on a real number. -/

theorem proof21 : obligation21 := ⟨True.intro, fun _ _ _ _ h => h.2.2⟩

theorem proof22 : obligation22 := ⟨True.intro, fun _ _ _ _ h v => (h v).2.2⟩

theorem proof23 : obligation23 := ⟨True.intro, fun _ n hn _ h =>
  h 1 ⟨⟨1, by norm_num⟩, le_refl 1, le_trans (by norm_num) hn.2⟩ n ⟨hn.1, le_trans (by norm_num) hn.2, le_refl n⟩
    (fun e => by have h2 := hn.2; rw [← e] at h2; norm_num at h2)⟩

/-! A notion with a variable of its result as a parameter. -/

theorem defined9 : wellDefined9 := True.intro

theorem defined10 : wellDefined10 := True.intro

theorem defined11 : wellDefined11 := True.intro

theorem proof24 : obligation24 := ⟨True.intro, fun _ _ H => ⟨⟨H, rfl⟩, fun h _ => by rw [one_mul, mul_one]⟩⟩

theorem proof25 : obligation25 := ⟨True.intro, fun _ _ _ h => by rw [h, h]⟩

theorem proof26 : obligation26 := ⟨True.intro, fun _ _ _ _ _ h p hp => h.2.2 p hp.1 p hp.1 hp.2⟩

/-! The largest value over the elements of a type: it exists, here the value `0`. -/

theorem proof27 : obligation27 :=
  ⟨fun _ y _ hz => ⟨0, ⟨⟨y, hz y⟩, fun _ ⟨a, ha⟩ => le_of_eq (by rw [← ha, hz a])⟩,
      fun _ ⟨⟨a, ha⟩, _⟩ => by rw [← ha, hz a]⟩,
    fun _ h u hu =>
      have hex : ∃ m : ℝ, (∃ p, u p = m) ∧ ∀ y : ℝ, (∃ q, u q = y) → y ≤ m :=
        ⟨0, ⟨h, hu h⟩, fun _ ⟨q, hq⟩ => le_of_eq (by rw [← hq, hu q])⟩
      (Classical.epsilon_spec hex).2 (u h) ⟨h, rfl⟩⟩

/-! A family: a function of the index, defined at the indices. -/

theorem proof28 : obligation28 := ⟨True.intro, fun _ _ h => h⟩

theorem proof29 : obligation29 := ⟨fun _ _ _ => ⟨0, by norm_num⟩, fun _ _ h => h 0 ⟨0, by norm_num⟩⟩

/-! A map beside an object of its domain; an operator defined before its object. -/

theorem proof30 : obligation30 := ⟨True.intro, fun _ _ _ _ => rfl⟩

theorem defined12 : wellDefined12 := True.intro

theorem proof31 : obligation31 := ⟨True.intro, fun _ g x => two_mul (g x)⟩

/-! A list of binders after a claim; a sum over the elements with a condition. -/

theorem proof32 : obligation32 :=
  ⟨True.intro, fun _ _ hN _ _ => le_add_of_nonneg_right (le_trans (by norm_num) hN.2)⟩

theorem proof33 : obligation33 :=
  ⟨fun _ _ _ => Set.toFinite _, fun _ _ _ => finsum_nonneg fun _ => finsum_nonneg fun hv => le_of_lt hv⟩

end TypeNotions.Proofs
