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
theorem proof15 : obligation15 := ⟨True.intro, fun G _ _ K => by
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
theorem proof20 : obligation20 := ⟨True.intro, fun _ _ I _ => isIdealOf_univ.mpr ⟨I, rfl⟩⟩
theorem proof21 : obligation21 := ⟨True.intro, fun _ _ M hM => isPrimeIdealOf_univ.mpr ⟨M, hM.isPrime, rfl⟩⟩
theorem proof22 : obligation22 := ⟨True.intro, fun _ _ I J => isIdealOf_univ.mpr ⟨I ⊓ J, rfl⟩⟩
theorem proof23 : obligation23 := ⟨True.intro, fun R _ T I hI => by
  obtain ⟨⟨A, rfl⟩, -, hA⟩ := hI
  exact ⟨⟨A ⊓ T.toAddSubgroup, rfl⟩, Set.inter_subset_right, fun s hs a ha =>
    ⟨⟨(hA s (Set.mem_univ s) a ha.1).1, T.mul_mem hs ha.2⟩,
      ⟨(hA s (Set.mem_univ s) a ha.1).2, T.mul_mem ha.2 hs⟩⟩⟩⟩
theorem proof24 : obligation24 := ⟨True.intro, fun R _ S _ f hf => by
  obtain ⟨ψ, rfl⟩ := hf
  exact isIdealOf_univ.mpr ⟨RingHom.ker ψ, by ext x; simp [kerZero, RingHom.mem_ker]⟩⟩
theorem proof25 : obligation25 := ⟨True.intro, fun _ _ S => S.one_mem⟩
theorem proof26 : obligation26 := ⟨True.intro, fun _ _ x hx => IsUnit.mk0 x hx⟩
theorem proof27 : obligation27 := ⟨True.intro, fun _ _ x hx => isUnitIn_univ.mpr (IsUnit.mk0 x hx)⟩
theorem proof28 : obligation28 := ⟨True.intro, fun _ _ _ hu _ hv =>
  isUnitIn_univ.mpr ((isUnitIn_univ.mp hu).mul (isUnitIn_univ.mp hv))⟩
theorem proof29 : obligation29 := ⟨True.intro, fun _ _ _ h => h.isUnit_one_add⟩
theorem proof30 : obligation30 := ⟨True.intro, fun R _ e h => by
  simp only [mul_sub, sub_mul, one_mul, mul_one, h]
  abel⟩
theorem proof31 : obligation31 := ⟨True.intro, fun _ _ H h _ =>
  ⟨⟨H, rfl⟩, fun hall => Set.infinite_univ (h.subset fun g _ => hall g)⟩⟩

theorem proof32 : obligation32 := ⟨True.intro, fun _ _ M hM => isPrimeIdealOf_univ.mpr ⟨M, hM.isPrime, rfl⟩⟩
theorem proof33 : obligation33 := ⟨True.intro, fun R _ _ _ P _ h => by
  obtain ⟨x, hx, hx0⟩ := h
  refine isMaximalIdealOf_univ.mpr ⟨P, IsPrime.to_maximal_ideal (fun hbot => hx0 ?_), rfl⟩
  rw [hbot] at hx
  simpa using hx⟩
theorem proof34 : obligation34 := ⟨True.intro, fun G _ K _ h =>
  isNormalIn_univ.mpr ⟨K, ⟨fun n hn g => by rw [h n hn]; simp⟩, rfl⟩⟩
theorem proof35 : obligation35 := ⟨fun _ _ _ _ _ => ⟨⊤, Subring.coe_top⟩, fun _ _ _ _ h => h⟩
theorem proof36 : obligation36 := ⟨True.intro, fun G _ _ _ h2 hfac => by
  have hc : cardOf (Set.univ : Set G) = (Nat.card G : ℝ) := by simp [cardOf, Set.ncard_univ]
  rw [hc] at h2 hfac
  have hp : (Nat.card G).Prime := by
    rw [Nat.prime_def]
    refine ⟨by exact_mod_cast h2, fun m ⟨k, hk⟩ => ?_⟩
    rcases hfac m k ⟨⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩, by exact_mod_cast hk.symm⟩ with h | h
    · left
      exact_mod_cast h
    · right
      have : k = 1 := by exact_mod_cast h
      rw [hk, this, mul_one]
  have := Fact.mk hp
  exact isCyclic_of_prime_card rfl⟩
theorem proof37 : obligation37 := ⟨True.intro, fun G _ g h => by
  have h1 : 0 < orderOf g := by
    have := h.1
    simp only [orderOfElt] at this
    exact_mod_cast this
  have h2 : orderOf g ≤ 2 := by
    have := h.2
    simp only [orderOfElt] at this
    exact_mod_cast this
  have hd : orderOf g ∣ 2 := by
    interval_cases (orderOf g) <;> simp
  exact orderOf_dvd_iff_pow_eq_one.mp hd⟩
theorem proof38 : obligation38 := ⟨True.intro, fun R _ A B =>
  isIdealOf_univ.mpr ⟨A ⊔ B, by ext x; simp [setAdd, Submodule.mem_sup]⟩⟩
open Pointwise in
theorem proof39 : obligation39 := ⟨True.intro, fun G _ A B _ => by
  refine ⟨A ⊔ B, ?_⟩
  rw [Subgroup.mul_normal]
  ext x
  simp [setMul, Set.mem_mul]⟩
theorem proof40 : obligation40 := ⟨True.intro, fun H _ _ S h x y hxy => by
  have h' : Orthonormal ℝ (fun z : S => (z : H)) := h
  exact h'.2 (show (⟨x, hxy.1.1⟩ : S) ≠ ⟨y, hxy.1.2⟩ from fun e => hxy.2 (congrArg Subtype.val e))⟩
theorem proof41 : obligation41 := ⟨True.intro, fun _ _ _ _ _ ⟨_, hK⟩ => hK.uniformContinuous⟩
theorem proof42 : obligation42 := ⟨True.intro, fun _ _ _ ⟨_, _, hK⟩ => hK.continuous⟩
theorem proof43 : obligation43 := ⟨True.intro, fun _ _ _ _ _ h => h.injective⟩
theorem proof44 : obligation44 := ⟨True.intro, fun G _ φ h => by
  obtain ⟨⟨ψ, rfl⟩, -⟩ := h
  exact ψ.map_one⟩
theorem proof45 : obligation45 := ⟨True.intro, fun _ _ _ _ _ _ hU _ hW => by
  obtain ⟨A, rfl⟩ := hU
  obtain ⟨B, rfl⟩ := hW
  exact ⟨A ⊓ B, rfl⟩⟩
theorem proof46 : obligation46 := ⟨True.intro, fun _ _ _ _ _ _ _ hW => by
  obtain ⟨A, rfl⟩ := hW
  exact A.zero_mem⟩

/-! Quotients: the statements are about Mathlib's `G ⧸ N` and `R ⧸ I`. -/

theorem proof47 : obligation47 := ⟨True.intro, fun G _ N _ => by
  constructor
  · intro h a b
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact h _ _
  · intro h x y
    induction x using QuotientGroup.induction_on with | _ a => ?_
    induction y using QuotientGroup.induction_on with | _ b => ?_
    have e := h a b
    rw [← QuotientGroup.eq_one_iff] at e
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at e
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e⟩
theorem proof48 : obligation48 := ⟨True.intro, fun _ _ I =>
  (Ideal.Quotient.isDomain_iff_prime I).trans
    ⟨fun h => isPrimeIdealOf_univ.mpr ⟨I, h, rfl⟩, fun h => by
      obtain ⟨J, hJ, e⟩ := isPrimeIdealOf_univ.mp h
      exact SetLike.coe_injective e ▸ hJ⟩⟩
theorem proof49 : obligation49 := ⟨fun _ _ _ N _ => ⟨⟨⊤, Subgroup.coe_top⟩, ⟨N, rfl⟩⟩, fun G _ _ N _ => by
  simp only [cardOf, indexIn, Subgroup.closure_eq, Subgroup.closure_univ, Subgroup.relIndex_top_right,
    Set.ncard_univ]
  rfl⟩
theorem proof50 : obligation50 := ⟨True.intro, fun _ _ _ _ a b => mul_comm a b⟩
theorem proof51 : obligation51 := ⟨True.intro, fun _ _ _ _ H => H.one_mem⟩
theorem proof52 : obligation52 := ⟨True.intro, fun _ _ N _ _ =>
  isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)⟩

theorem proof53 : obligation53 := ⟨True.intro, fun _ _ I =>
  ⟨fun h => isMaximalIdealOf_univ.mpr
      ⟨I, Ideal.Quotient.maximal_of_isField I h.isField, rfl⟩, fun h => by
    obtain ⟨J, hJ, e⟩ := isMaximalIdealOf_univ.mp h
    obtain rfl := SetLike.coe_injective e
    exact ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mp hJ⟩⟩⟩
theorem proof54 : obligation54 := ⟨True.intro, fun _ _ h => h.isField.isDomain⟩

theorem proof55 : obligation55 := ⟨True.intro, fun _ _ _ _ => isClosed_singleton⟩
theorem proof56 : obligation56 := ⟨True.intro, fun _ _ _ => inferInstance⟩
theorem proof57 : obligation57 := ⟨True.intro, fun _ _ _ => subset_closure rfl⟩

/-! A set as a domain: the statements are about Lean's subtypes. -/

theorem proof58 : obligation58 := ⟨True.intro, fun _ _ _ _ hf _ _ h => congrArg Subtype.val (hf h)⟩
theorem proof59 : obligation59 := ⟨True.intro, fun _ _ _ f h => (f h).2⟩
theorem proof60 : obligation60 := ⟨True.intro, fun _ _ _ _ f x => (f (f x)).2⟩
theorem proof61 : obligation61 := ⟨True.intro, fun _ _ _ _ hg b => (hg b).imp fun _ e => congrArg Subtype.val e⟩
theorem proof62 : obligation62 := ⟨True.intro, fun _ _ _ _ hf h => (hf.2 h).imp fun _ e => congrArg Subtype.val e⟩
theorem proof63 : obligation63 := ⟨True.intro, fun _ _ a f => (f a).2⟩

/-! The definition asks nothing to be defined. -/

theorem defined0 : wellDefined0 := True.intro

theorem proof64 : obligation64 := ⟨True.intro, fun _ _ _ f ⟨_, _, h⟩ a b => (h (f a) (f b)).trans (h a b)⟩

theorem proof65 : obligation65 := ⟨True.intro, fun _ _ _ hf _ _ h _ => by rw [hf h]⟩
theorem proof66 : obligation66 := ⟨True.intro, fun _ _ f B h => ⟨f B, h B⟩⟩
theorem proof67 : obligation67 := ⟨True.intro, fun _ _ _ h x => add_pos_of_nonneg_of_pos (h x) one_pos⟩

/-! A set that a formula names: its definition asks nothing, and an element of the subtype has
the property. -/

theorem defined1 : wellDefined1 := True.intro
theorem defined2 : wellDefined2 := True.intro
theorem proof68 : obligation68 := ⟨True.intro, fun _ _ g s => (g s).2⟩
theorem proof69 : obligation69 := ⟨fun _ _ _ _ hr _ _ => hr, fun _ _ _ _ _ f x => (f x).2⟩

/-! A subset of the set. The image of a subset is meaningful because the subset is in the set:
every element of it is an element of the subtype. -/

theorem proof70 : obligation70 := ⟨True.intro, fun _ _ f _ _ c _ => (f c).2⟩
theorem proof71 : obligation71 :=
  ⟨fun _ _ _ _ _ hC _ hD _ => ⟨fun p hp => ⟨⟨p, hC p hp⟩, rfl⟩, fun _ p hp => ⟨⟨p, hD p hp⟩, rfl⟩⟩,
   fun _ _ f hf _ hC _ _ h x hx => by
    obtain ⟨d, hd, e⟩ := h (f ⟨x, hC x hx⟩) ⟨⟨x, hC x hx⟩, hx, rfl⟩
    have hdx := hf e
    subst hdx
    exact hd⟩
theorem proof72 : obligation72 :=
  ⟨fun _ _ _ _ hC _ b hb => ⟨⟨b, hC b hb⟩, rfl⟩,
   fun _ _ _ _ _ k hk => by
    obtain ⟨a, _, rfl⟩ := hk
    exact a.2⟩

/-! The quotient by an equivalence relation: Lean's lemmas about `Quotient`. -/

theorem proof73 : obligation73 := ⟨True.intro, fun _ s _ _ h => s.iseqv.symm h⟩
theorem proof74 : obligation74 := ⟨True.intro, fun _ _ h => ⟨h.1, h.2.1 _ _, h.2.2 _ _ _⟩⟩
theorem proof75 : obligation75 :=
  ⟨True.intro, fun _ _ _ _ => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩⟩
theorem proof76 : obligation76 := ⟨True.intro, fun _ _ q => Quot.exists_rep q⟩
theorem proof77 : obligation77 :=
  ⟨True.intro, fun _ _ _ _ g h x y hxy => (h x).symm.trans ((congrArg g (Quotient.sound hxy)).trans (h y))⟩
theorem proof78 : obligation78 :=
  ⟨True.intro, fun _ _ g x => (Quot.exists_rep (g (Quotient.mk _ x))).imp fun _ h => h.symm⟩

/-! A relation that the article defines. That it is an equivalence relation is a claim of
the article, and an obligation of every claim about the quotient by it. A map defined on
the classes by its values on representatives is `Quotient.lift`. -/

theorem defined3 : wellDefined3 := True.intro
theorem defined4 : wellDefined4 := True.intro
theorem defined5 : wellDefined5 := True.intro

theorem sameValue {X Y : Type} (f : X → Y) : Equivalence (fun x y : X => f x = f y) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem proof79 : obligation79 := ⟨True.intro, fun _ _ f => sameValue f⟩
theorem proof80 : obligation80 :=
  ⟨fun _ _ f _ _ _ _ _ => sameValue f, fun _ _ _ _ _ _ => ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩⟩
theorem proof81 : obligation81 :=
  ⟨fun _ _ f _ _ _ _ _ => sameValue f, fun _ _ f _ => ⟨Quotient.lift f (fun _ _ e => e), fun _ => rfl⟩⟩
theorem proof82 : obligation82 :=
  ⟨fun _ _ f _ _ _ _ _ => sameValue f, fun _ _ _ _ g hg q r e => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    obtain ⟨b, rfl⟩ := Quot.exists_rep r
    exact Quotient.sound ((hg a).symm.trans (e.trans (hg b)))⟩
theorem proof83 : obligation83 := ⟨True.intro, fun _ _ _ f hf => ⟨Quotient.lift f hf, fun _ => rfl⟩⟩
theorem proof84 : obligation84 :=
  ⟨True.intro, fun _ _ _ _ _ hg q _ => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact ⟨a, hg a⟩⟩

/-! The product of two types: Lean's `Prod`. -/

theorem proof85 : obligation85 := ⟨True.intro, fun _ _ _ => rfl⟩
theorem proof86 : obligation86 := ⟨True.intro, fun _ _ x y => ⟨(x, y), rfl, rfl⟩⟩
theorem proof87 : obligation87 :=
  ⟨True.intro, fun _ _ _ _ hf _ _ _ _ h => congrArg Prod.fst (hf h)⟩
theorem proof88 : obligation88 := ⟨True.intro, fun _ _ g x => ⟨(g x).2, rfl⟩⟩
theorem proof89 : obligation89 := ⟨True.intro, fun _ _ _ _ _ h => h 1 1⟩
theorem proof90 : obligation90 := ⟨True.intro, fun _ _ x h => ⟨x, h x⟩⟩
theorem proof91 : obligation91 := ⟨True.intro, fun _ _ _ _ _ h => h.1⟩
theorem proof92 : obligation92 := ⟨True.intro, fun _ _ _ a _ b _ => dist_comm a b⟩
theorem proof93 : obligation93 := ⟨True.intro, fun _ _ _ q => ⟨q.1, rfl⟩⟩
theorem proof94 : obligation94 := ⟨True.intro, fun _ _ _ _ _ h => Quotient.sound h⟩
theorem proof95 : obligation95 :=
  ⟨True.intro, fun _ _ f s h => ⟨(s : _ × _).2, by rw [h s]; exact s.2⟩⟩

theorem defined6 : wellDefined6 := True.intro
theorem defined7 : wellDefined7 := True.intro

theorem proof96 : obligation96 := ⟨True.intro, fun _ _ h x y => h.2 x y⟩
theorem proof97 : obligation97 := ⟨True.intro, fun _ _ _ _ h => Prod.ext h.1 h.2⟩
theorem proof98 : obligation98 := ⟨True.intro, fun _ _ h x => h x 0⟩
theorem proof99 : obligation99 := ⟨True.intro, fun _ _ _ _ _ h s => by rw [h s]; exact s.2.1⟩

/-! Operations, relations and notation of the article. -/

theorem defined8 : wellDefined8 := True.intro
theorem defined9 : wellDefined9 := True.intro
theorem defined10 : wellDefined10 := True.intro
theorem defined11 : wellDefined11 := True.intro

theorem proof100 : obligation100 := ⟨True.intro, fun _ _ h x y z w => by rw [h, h]⟩
theorem proof101 : obligation101 := ⟨True.intro, fun _ _ e he u hu => ((hu e).2).symm.trans (he u).1⟩
theorem proof102 : obligation102 := ⟨True.intro, fun _ _ hc e he x => ⟨he x, (hc x e).trans (he x)⟩⟩
theorem proof103 : obligation103 := ⟨True.intro, fun _ _ _ h x => h x x x⟩
theorem proof104 : obligation104 := ⟨True.intro, fun _ _ _ h g => (h 1 g).trans (mul_one g)⟩
theorem proof105 : obligation105 := ⟨True.intro, fun _ _ _ h a ha => h _ (h a ha a ha) a ha⟩
theorem proof106 : obligation106 := ⟨True.intro, fun _ _ _ h _ _ => h _ _⟩
theorem proof107 : obligation107 := ⟨True.intro, fun _ _ _ h x y => h (x, y)⟩
theorem proof108 : obligation108 := ⟨True.intro, fun _ _ _ _ _ => rfl⟩
theorem proof109 : obligation109 := ⟨True.intro, fun _ _ _ _ _ => rfl⟩
theorem proof110 : obligation110 := ⟨True.intro, fun _ _ h _ _ _ hxy => h _ _ _ hxy.1 hxy.2⟩
theorem proof111 : obligation111 := ⟨True.intro, fun _ _ q => Quot.exists_rep q⟩
theorem proof112 : obligation112 := ⟨True.intro, fun _ _ f => sameValue f⟩
theorem proof113 : obligation113 := ⟨True.intro, fun _ _ _ => rfl⟩

theorem proof114 : obligation114 := ⟨True.intro, fun _ _ _ _ => rfl⟩
theorem proof115 : obligation115 := ⟨True.intro, fun _ _ _ _ => rfl⟩

theorem proof116 : obligation116 := ⟨True.intro, fun _ _ _ h => (congrArg _ h).trans h⟩
theorem proof117 : obligation117 := ⟨True.intro, fun _ _ _ _ h => (congrArg _ h).trans h⟩

/-! The structures that a built type has from its types: Mathlib's lemmas about subgroups,
subspaces and products. -/

theorem proof118 : obligation118 := ⟨True.intro, fun _ _ _ _ ⟨φ, hφ⟩ a b => by
  subst hφ; exact congrArg Subtype.val (φ.map_mul a b)⟩
theorem proof119 : obligation119 := ⟨True.intro, fun _ _ _ _ ⟨φ, hφ⟩ => by subst hφ; exact φ.map_one⟩
theorem proof120 : obligation120 := ⟨True.intro, fun _ _ _ _ ⟨φ, hφ⟩ => by subst hφ; exact φ.map_zero⟩
theorem proof121 : obligation121 := ⟨True.intro, fun _ _ _ _ _ _ hf g hg => by
  have : g = fun a => _ := funext hg
  rw [this]; exact hf.comp continuous_subtype_val⟩
theorem proof122 : obligation122 := ⟨True.intro, fun _ _ _ _ hf a b => hf.dist_eq a b⟩
theorem proof123 : obligation123 := ⟨True.intro, fun G _ H _ _ hf => ⟨MonoidHom.fst G H, (funext hf).symm⟩⟩
theorem proof124 : obligation124 := ⟨True.intro, fun _ _ _ _ p q => mul_comm p q⟩
theorem proof125 : obligation125 := ⟨True.intro, fun _ _ _ _ p => add_zero p⟩
theorem proof126 : obligation126 := ⟨True.intro, fun _ _ _ _ f hf => by
  have : f = Prod.fst := funext hf
  rw [this]; exact continuous_fst⟩

/-! A structure named with its symbols, and a relation that is an order. -/

theorem proof127 : obligation127 := ⟨True.intro, fun _ _ x y z => mul_assoc x y z⟩
theorem proof128 : obligation128 := ⟨True.intro, fun _ _ _ _ _ ⟨φ, hφ⟩ x y => by subst hφ; exact φ.map_mul x y⟩
theorem proof129 : obligation129 := ⟨True.intro, fun _ _ a b c => mul_add a b c⟩
theorem proof130 : obligation130 := ⟨True.intro, fun _ _ _ _ _ h => le_trans h.1 h.2⟩
theorem proof131 : obligation131 := ⟨True.intro, fun _ _ h x y hxy => h.antisymm x y hxy.1 hxy.2⟩
theorem proof132 : obligation132 := ⟨True.intro, fun _ _ h => { refl := h.1, trans := h.2 }⟩

/-! A set that a result defines under a hypothesis of the result: the hypothesis is what
makes a claim about the set meaningful. -/

theorem defined12 : wellDefined12 := True.intro
theorem proof133 : obligation133 :=
  ⟨fun _ _ _ h _ => ⟨h, fun _ _ => ⟨h, fun _ => h⟩⟩, fun _ _ _ h _ _ _ _ => h _⟩

/-! A notion that the article defines for a relation, an operation, a subset or a map, and
the words before a noun with its complement. -/

theorem defined13 : wellDefined13 := True.intro
theorem defined14 : wellDefined14 := True.intro
theorem defined15 : wellDefined15 := True.intro
theorem defined16 : wellDefined16 := True.intro
theorem proof134 : obligation134 := ⟨True.intro, fun _ _ h x hx => h.2 ⟨x, hx⟩⟩
theorem proof135 : obligation135 := ⟨True.intro, fun _ _ hs hn => ⟨hs, fun ⟨x, hx⟩ => hn x hx⟩⟩
theorem proof136 : obligation136 := ⟨True.intro, fun _ _ h x => by rw [h x]; exact h x⟩
theorem proof137 : obligation137 := ⟨True.intro, fun _ _ hA _ hB x =>
  ⟨fun _ => Classical.byContradiction fun h => hB ⟨x, h⟩, fun _ => Classical.byContradiction fun h => hA ⟨x, h⟩⟩⟩
theorem proof138 : obligation138 := ⟨True.intro, fun _ _ h => Classical.not_not.mp h⟩
theorem proof139 : obligation139 := ⟨True.intro, fun _ f h a b hab => by
  have := congrArg f hab
  rwa [h a, h b] at this⟩
theorem proof140 : obligation140 := ⟨True.intro, fun _ _ B => Set.toFinite B⟩

/-! The sum and the product over the elements of a finite set of elements of a type are
Mathlib's `∑ᶠ x ∈ A, f x` and `∏ᶠ x ∈ A, f x`: a proof turns them into sums over a `Finset`
(`finsum_mem_eq_finite_toFinset_sum`, `finsum_eq_sum_of_fintype`). A claim with one is
meaningful where the set is finite. What the result of a definition asks of its type (that
it is finite) is part of the notion, and a proof takes it out of the notion. -/

theorem defined17 : wellDefined17 := True.intro
theorem defined18 : wellDefined18 := fun _ _ _ _ _ _ _ => inferInstance
theorem defined19 : wellDefined19 := fun _ _ _ _ _ _ _ _ => ⟨inferInstance, Set.toFinite _⟩
theorem proof141 : obligation141 := ⟨fun _ _ y _ => ⟨Set.toFinite y, Set.toFinite _⟩, fun V _ A f => by
  have := Fintype.ofFinite V
  classical
  show ∑ᶠ x ∈ A, f x ≤ ∑ᶠ x ∈ (Set.univ : Set V), |f x|
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite A), finsum_mem_univ, finsum_eq_sum_of_fintype]
  calc ∑ i ∈ (Set.toFinite A).toFinset, f i ≤ ∑ i ∈ (Set.toFinite A).toFinset, |f i| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
    _ ≤ ∑ i, |f i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => abs_nonneg _⟩
theorem proof142 : obligation142 := ⟨fun _ _ h => h, fun V A hA => by
  show ∑ᶠ _x ∈ A, (1 : ℝ) = cardOf A
  rw [finsum_mem_eq_finite_toFinset_sum _ hA]
  simp [cardOf, Set.ncard_eq_toFinset_card A hA]⟩
theorem proof143 : obligation143 := ⟨fun _ _ h => h, fun V A _ => by
  show ∏ᶠ _x ∈ A, (1 : ℝ) = 1
  exact finprod_mem_one A⟩
theorem proof144 : obligation144 := ⟨fun _ _ _ _ _ => ⟨Set.toFinite _, fun _ => Set.toFinite _, Set.toFinite _⟩, fun X _ Y _ f => by
  show ∑ᶠ p ∈ (Set.univ : Set (X × Y)), f p = ∑ᶠ x ∈ (Set.univ : Set X), ∑ᶠ y ∈ (Set.univ : Set Y), f (x, y)
  simp only [finsum_mem_univ]
  exact finsum_curry f (Set.toFinite _)⟩
theorem proof145 : obligation145 := ⟨fun _ _ _ _ => ⟨Set.toFinite _, Set.toFinite _⟩, fun G _ _ f => by
  show ∑ᶠ g ∈ (Set.univ : Set G), f g = ∑ᶠ g ∈ (Set.univ : Set G), f g⁻¹
  simp only [finsum_mem_univ]
  exact (finsum_comp_equiv (Equiv.inv G)).symm⟩
theorem proof146 : obligation146 := ⟨fun _ _ _ _ _ _ => ⟨inferInstance, inferInstance⟩, fun _ _ _ h v w => ⟨h.1 v w, h.1 w v⟩⟩
theorem proof147 : obligation147 := ⟨fun _ _ _ _ _ _ => ⟨fun _ => inferInstance, Set.toFinite _⟩, fun V _ d _ r hr => by
  obtain ⟨_, _, _, _, h⟩ := hr.1
  have := Fintype.ofFinite V
  show ∑ᶠ v ∈ (Set.univ : Set V), cardOf {w | N r v w} = d * cardOf (Set.univ : Set V)
  simp only [finsum_mem_univ]
  rw [finsum_eq_sum_of_fintype]
  have h' : ∀ v : V, cardOf {w | N r v w} = d := h
  rw [Finset.sum_congr rfl fun v _ => h' v]
  simp [cardOf, Set.ncard_univ, Nat.card_eq_fintype_card, mul_comm]⟩
theorem proof148 : obligation148 := ⟨True.intro, fun V _ d _ r hr _ => by
  obtain ⟨_, _, _, _, h⟩ := hr.1
  refine ⟨inferInstance, hr.2, fun _ => 1, ⟨Classical.arbitrary V, one_ne_zero⟩, fun v => ?_⟩
  have h' : cardOf {w | N r v w} = d := h v
  show ∑ᶠ _w ∈ {w | N r v w}, (1 : ℝ) = d * 1
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), mul_one, ← h']
  simp [cardOf, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]⟩

theorem defined20 : wellDefined20 := fun _ _ _ => Set.toFinite _
theorem defined21 : wellDefined21 := fun _ _ _ => Set.toFinite _
theorem proof149 : obligation149 := ⟨True.intro, fun _ _ _ h => h⟩

/-! A set of relations or of maps on a finite type is finite (`Set.toFinite`: the type of the
relations is finite), and a set of them that the article describes by a condition is a subset
with fewer elements. A map on such a set is a map on its subtype. -/

theorem proof150 : obligation150 := ⟨True.intro, fun _ _ G _ => Set.toFinite G⟩
theorem proof151 : obligation151 := ⟨True.intro, fun _ _ h g hg => (h g).mp hg⟩
theorem proof152 : obligation152 := ⟨True.intro, fun _ _ G _ H hH => by
  show ((H.ncard : ℕ) : ℝ) ≤ ((G.ncard : ℕ) : ℝ)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun r hr => ((hH r).mp hr).1) (Set.toFinite G))⟩
theorem proof153 : obligation153 := ⟨fun _ _ _ _ _ => ⟨Set.toFinite _, Set.toFinite _⟩, fun V _ G _ g => by
  have := Fintype.ofFinite ↥G
  show ∑ᶠ r ∈ (Set.univ : Set ↥G), g r ≤ ∑ᶠ r ∈ (Set.univ : Set ↥G), |g r|
  simp only [finsum_mem_univ]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => le_abs_self _⟩
theorem proof154 : obligation154 := ⟨True.intro, fun _ _ _ _ G _ B hB _ => by
  show ((B.ncard : ℕ) : ℝ) ≤ ((G.ncard : ℕ) : ℝ)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard hB (Set.toFinite G))⟩

/-! The integers from one number to another: a condition on a real number. -/

theorem proof155 : obligation155 := ⟨True.intro, fun _ _ _ _ h => h.2.2⟩
theorem proof156 : obligation156 := ⟨True.intro, fun _ _ _ _ h v => (h v).2.2⟩
theorem proof157 : obligation157 := ⟨True.intro, fun _ n hn _ h =>
  h 1 ⟨⟨1, by norm_num⟩, le_refl 1, le_trans (by norm_num) hn.2⟩ n ⟨hn.1, le_trans (by norm_num) hn.2, le_refl n⟩
    (fun e => by have h2 := hn.2; rw [← e] at h2; norm_num at h2)⟩

/-! A notion with a variable of its result as a parameter. -/

theorem defined22 : wellDefined22 := True.intro
theorem defined23 : wellDefined23 := True.intro
theorem defined24 : wellDefined24 := True.intro
theorem proof158 : obligation158 := ⟨True.intro, fun _ _ H => ⟨⟨H, rfl⟩, fun h _ => by rw [one_mul, mul_one]⟩⟩
theorem proof159 : obligation159 := ⟨True.intro, fun _ _ _ h => by rw [h, h]⟩
theorem proof160 : obligation160 := ⟨True.intro, fun _ _ _ _ _ h p hp => h.2.2 p hp.1 p hp.1 hp.2⟩

/-! The largest value over the elements of a type: it exists, here the value `0`. -/

theorem proof161 : obligation161 :=
  ⟨fun _ y _ hz => ⟨0, ⟨⟨y, hz y⟩, fun _ ⟨a, ha⟩ => le_of_eq (by rw [← ha, hz a])⟩,
      fun _ ⟨⟨a, ha⟩, _⟩ => by rw [← ha, hz a]⟩,
    fun _ h u hu =>
      have hex : ∃ m : ℝ, (∃ p, u p = m) ∧ ∀ y : ℝ, (∃ q, u q = y) → y ≤ m :=
        ⟨0, ⟨h, hu h⟩, fun _ ⟨q, hq⟩ => le_of_eq (by rw [← hq, hu q])⟩
      (Classical.epsilon_spec hex).2 (u h) ⟨h, rfl⟩⟩

/-! A family: a function of the index, defined at the indices. -/

theorem proof162 : obligation162 := ⟨True.intro, fun _ _ h => h⟩
theorem proof163 : obligation163 := ⟨fun _ _ _ => ⟨0, by norm_num⟩, fun _ _ h => h 0 ⟨0, by norm_num⟩⟩

/-! A map beside an object of its domain; an operator defined before its object. -/

theorem proof164 : obligation164 := ⟨True.intro, fun _ _ _ _ => rfl⟩
theorem defined25 : wellDefined25 := True.intro
theorem proof165 : obligation165 := ⟨True.intro, fun _ g x => two_mul (g x)⟩

/-! A list of binders after a claim; a sum over the elements with a condition. -/

theorem proof166 : obligation166 :=
  ⟨True.intro, fun _ _ hN _ _ => le_add_of_nonneg_right (le_trans (by norm_num) hN.2)⟩
theorem proof167 : obligation167 :=
  ⟨fun _ _ _ => Set.toFinite _, fun _ _ _ => finsum_nonneg fun _ => finsum_nonneg fun hv => le_of_lt hv⟩

end TypeSubs.Proofs
