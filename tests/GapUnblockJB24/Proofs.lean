import GapUnblockJB24.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB24.Proofs
open GapUnblockJB24 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f h
  have h1 : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion f := h.1
  have h2 : CategoryTheory.Epi f.base := h.2
  exact AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.to_iso f⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso MeasCat.Measure f⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso Borel f⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X h
  obtain ⟨x, hx⟩ := (CategoryTheory.ConcreteCategory.bijective_of_isIso (MeasCat.Giry.η.app X)).2 (0 : MeasureTheory.Measure X)
  have h1 : MeasureTheory.Measure.dirac x = (0 : MeasureTheory.Measure X) := hx
  have h2 := congrArg (fun m : MeasureTheory.Measure X => m Set.univ) h1
  simp at h2⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro x y h r hr
  have e : ((r / 2 : ℝ) : Hyperreal) + ((r / 2 : ℝ) : Hyperreal) = (r : Hyperreal) := by rw [← Hyperreal.coe_add]; congr 1; ring
  rw [← e]
  exact (abs_add_le x y).trans_lt (add_lt_add (h.1 _ (by linarith)) (h.2 _ (by linarith)))⟩
/-- The infinitesimal hyperreal numbers by their Archimedean class. -/
theorem infinitesimal_iff (x : Hyperreal) : (∀ r : ℝ, 0 < r → |x| < (r : Hyperreal)) ↔ 0 < ArchimedeanClass.mk x := by
  rw [← ArchimedeanClass.mk_one, ArchimedeanClass.mk_lt_mk]
  constructor
  · intro h n
    have h1 := h (1 / (n + 1)) (by positivity)
    have h2 : (0 : Hyperreal) ≤ |x| := abs_nonneg x
    have e : ((1 / ((n : ℝ) + 1) : ℝ) : Hyperreal) * ((n : Hyperreal) + 1) = 1 := by
      have : (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by field_simp
      have h3 := Hyperreal.coe_eq_one.2 this
      rwa [Hyperreal.coe_mul, Hyperreal.coe_add, Hyperreal.coe_one] at h3
    rw [abs_one, nsmul_eq_mul]
    have hp : (0 : Hyperreal) < (n : Hyperreal) + 1 := by positivity
    calc (n : Hyperreal) * |x| ≤ |x| * ((n : Hyperreal) + 1) := by nlinarith
      _ < _ := (mul_lt_mul_of_pos_right h1 hp).trans_eq e
  · intro h r hr
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    have h1 := h n
    rw [abs_one, nsmul_eq_mul] at h1
    by_contra hc
    have hc := not_lt.1 hc
    have h3 : (1 : Hyperreal) ≤ (n : Hyperreal) * (r : Hyperreal) := by
      have : (1 : ℝ) ≤ n * r := by rw [div_lt_iff₀ hr] at hn; exact hn.le
      have h4 := Hyperreal.coe_le_coe.2 this
      rwa [Hyperreal.coe_mul, Hyperreal.coe_one] at h4
    have hn0 : (0 : Hyperreal) ≤ n := by positivity
    exact absurd h1 (not_lt.2 (h3.trans (mul_le_mul_of_nonneg_left hc hn0)))
/-- The finite hyperreal numbers by their Archimedean class. -/
theorem finite_iff (x : Hyperreal) (h : ∃ r : ℝ, |x| < (r : Hyperreal)) : 0 ≤ ArchimedeanClass.mk x := by
  obtain ⟨r, h⟩ := h
  rw [← ArchimedeanClass.mk_one, ArchimedeanClass.mk_le_mk]
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨n, h.le.trans ?_⟩
  rw [abs_one, nsmul_eq_mul, mul_one]; exact Hyperreal.coe_le_coe.2 hn.le
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun _ h => h, by
  unfold claim5; intro x h
  refine (infinitesimal_iff x).trans ?_
  refine Iff.trans ?_ ArchimedeanClass.stdPart_eq_zero.symm
  exact ⟨fun h => h.ne', fun h' => lt_of_le_of_ne (finite_iff x h) h'.symm⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; exact fun x h => ⟨1, h 1 one_pos⟩⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro x; exact ⟨|x| + 1, by rw [← Hyperreal.coe_abs]; exact Hyperreal.coe_lt_coe.2 (lt_add_one _)⟩, by
  unfold claim7; exact fun r => Hyperreal.stdPart_coe r⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; rintro x y z rfl ⟨r, h⟩ hy
  refine ⟨⟨r + 1, ?_⟩, ⟨r, h⟩⟩
  rw [Hyperreal.coe_add]; exact (abs_add_le x y).trans_lt (add_lt_add h (hy 1 one_pos)), by
  unfold claim8; rintro x y z rfl h hy
  exact ArchimedeanClass.stdPart_add_eq_left ((infinitesimal_iff y).1 hy)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro x rfl ⟨r, h⟩; exact absurd ((le_abs_self _).trans_lt h) (not_lt.2 (Hyperreal.coe_lt_omega r).le)⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro a h r hr
  rw [abs_lt, ← Hyperreal.coe_neg]
  obtain ⟨b, hb⟩ := h r hr
  have hn : ∀ᶠ n : ℕ in Filter.atTop, -r < a n ∧ a n < r := by
    refine Filter.eventually_atTop.2 ⟨⌈b⌉₊, fun n hn => ?_⟩
    have h1 := (hb n ⟨⟨n, rfl⟩, (Nat.le_ceil b).trans (by exact_mod_cast hn)⟩).2
    rw [sub_zero] at h1; exact abs_lt.1 h1
  have hh := hn.filter_mono Nat.hyperfilter_le_atTop
  exact ⟨Hyperreal.ofSeq_lt_ofSeq.2 (hh.mono fun _ h => h.1), Hyperreal.ofSeq_lt_ofSeq.2 (hh.mono fun _ h => h.2)⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ _ Y _ _ _ f h
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨IsometryEquiv.mk (Equiv.ofBijective f ⟨h.1.injective, h.2⟩) h.1⟩⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; intro X _ _ _ y hy
  have : y = Set.univ := Set.ext hy
  rw [this]; exact ⟨isCompact_univ, Set.univ_nonempty⟩, by
  unfold claim12; intro X _ _ _ A hA
  have : A = Set.univ := Set.ext hA
  subst this
  rw [dite_eq_left (⟨isCompact_univ, Set.univ_nonempty⟩ : IsCompact (Set.univ : Set X) ∧ (Set.univ : Set X).Nonempty)]
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨IsometryEquiv.mk (Equiv.Set.univ X) isometry_subtype_coe⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ _ _ Y _ _ _ h hX
  obtain ⟨e⟩ := GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 h
  exact Finite.of_equiv X e.toEquiv⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro X _ C K _ e ⟨n, i, rfl⟩; exact Topology.RelCWComplex.isCompact_closedCell⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro X _ C K ⟨rfl, _⟩ e ⟨n, i, rfl⟩ q hq; exact Topology.RelCWComplex.openCell_subset_complex n i hq⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; rintro X _ C K _ e ⟨n, i, rfl⟩ f ⟨m, j, rfl⟩ h w
  have h1 : ¬ Disjoint (Topology.RelCWComplex.openCell n i) (Topology.RelCWComplex.openCell m j) := fun hd => h (by
    rw [Set.disjoint_iff_inter_eq_empty.1 hd]; exact Set.ext fun a => ⟨fun h => absurd h (Set.notMem_empty a), fun h => absurd trivial h⟩)
  have e := Topology.RelCWComplex.eq_of_not_disjoint_openCell h1
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  rw [eq_of_heq e]⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; rintro X _ C K _ e ⟨n, i, rfl⟩; exact Topology.RelCWComplex.isCompact_cellFrontier⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; rintro X _ C K _ e _ ⟨n, hn, i, h | h⟩
  · exact ⟨n, i, h⟩
  · obtain rfl : n = 0 := by exact_mod_cast hn.symm
    exact ⟨0, i, by rw [← h, Topology.RelCWComplex.openCell_zero_eq_singleton, Topology.RelCWComplex.closedCell_zero_eq_singleton]⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; rintro X _ C K ⟨rfl, _⟩ e ⟨n, i, rfl⟩ q hq; exact Topology.RelCWComplex.cellFrontier_subset_complex n i hq⟩

end GapUnblockJB24.Proofs
