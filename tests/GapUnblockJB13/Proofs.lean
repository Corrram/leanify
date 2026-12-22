import GapUnblockJB13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB13.Proofs
open GapUnblockJB13 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun X _ _ _ y h _ _ => ⟨inferInstance, inferInstance, h⟩, by
  unfold claim0; intro X _ _ _ μ h p hp x A hA
  obtain rfl : A = {x} := Set.ext hA
  rw [hp, dite_eq_left ⟨inferInstance, inferInstance, h⟩]; rfl⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun I y hy z hz _ _ => ⟨hy, z, hz⟩, by
  unfold claim1; intro I A hA i hi w hw; rw [funext hw, dite_eq_left ⟨hA, i, hi⟩]; exact ⟨_, rfl⟩⟩
theorem ne_of {X : Type} {p : X → ℝ} {q : Convexity.StdSimplex ℝ X} (hq : ⇑q.weights = p) {a : X} (ha : ¬ p a = 0) : q.weights a ≠ 0 :=
  fun h => ha (by rw [← hq]; exact h)
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun X y ⟨q, hq⟩ z s hs _ _ => ⟨q, hq, s, hs.1, ne_of hq hs.2⟩, by
  unfold claim2; rintro X w ⟨r, hr⟩ A a ha u hu x hx
  have h : ∃ s : Convexity.StdSimplex ℝ X, ⇑s.weights = w ∧ ∃ x ∈ A, s.weights x ≠ 0 := ⟨r, hr, a, ha.1, ne_of hr ha.2⟩
  rw [hu, dite_eq_left h]; simp [Convexity.StdSimplex.restrict, hx]⟩
theorem fin_of {P : Type} {p : P} {A : Set P} (h : ∀ q, q ∈ A ↔ q = p) : A.Finite ∧ A.Nonempty := by
  obtain rfl : A = {p} := Set.ext h
  exact ⟨Set.finite_singleton p, Set.singleton_nonempty p⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun V _ _ P _ z s hs t => ⟨fun _ => fin_of hs, fun ht => by rw [funext ht, dite_eq_left (fin_of hs)]; exact ⟨_, rfl⟩⟩, by
  unfold claim3; intro V _ _ P _ p A hA w hw
  rw [dite_eq_left (fin_of hA)] at hw
  obtain rfl := funext hw
  rw [dite_eq_left ⟨_, rfl⟩, JBWeights_choose]
  obtain rfl : A = {p} := Set.ext hA
  have e : Convexity.StdSimplex.subBarycenter (K := ℝ) (fin_of hA).1.toFinset ((fin_of hA).1.toFinset_nonempty.2 (fin_of hA).2) = .single p := by
    rw [← Convexity.StdSimplex.subBarycenter_singleton]; congr 1; simp
  rw [e, AddTorsor.convexCombination_single]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X _ μ ⟨m, h, _⟩; exact ⟨m, h⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ m _ μ hμ; exact ⟨_, (funext hμ).symm, MeasureTheory.OuterMeasure.mkMetric'_isMetric m⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X _ μ ⟨m, rfl, hm⟩ U hU
  refine ⟨⟨m, rfl⟩, ?_⟩
  rw [JBOuter_of]; exact hm.borel_le_caratheodory _ (MeasurableSpace.measurableSet_generateFrom hU)⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; exact fun _ => le_rfl, by
  unfold claim7; intro r hr X _ m _ μ hμ ρ hρ A; rw [hμ, hρ]
  rw [ENNReal.ofReal_zero] at hr
  exact (le_iSup₂ (f := fun (r : ENNReal) (_ : 0 < r) => MeasureTheory.OuterMeasure.mkMetric'.pre m r) r hr) A⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; exact fun _ _ _ _ _ _ => zero_le_one, by
  unfold claim8; intro X x A hx μ hμ; rw [hμ, MeasureTheory.OuterMeasure.dirac_apply]; simp [hx]⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; exact fun _ _ z ⟨F, hF⟩ _ => ⟨fun _ => ⟨F, hF⟩, fun _ _ => ⟨F, hF⟩⟩, by
  unfold claim9; intro a b f hf μ hμ c hc
  rw [hμ, dite_eq_left hf, hc, QTStieltjesAux, dite_eq_left hf]
  exact ((Classical.choose hf).outer_Ioc a b).trans ((Classical.choose hf).measure_Ioc a b).symm⟩

end GapUnblockJB13.Proofs
