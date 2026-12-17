import GapUnblockJB38.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB38.Proofs
open GapUnblockJB38 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ _ _ μ V x A hA ⟨v, rfl⟩; exact v.measurableSet x A hA⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; rintro K _ E _ _ f U _ z _ ⟨rfl, hz⟩
  simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (MeromorphicOn.divisor f U) hz]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro Y _ _ X _ z hz s hs t; exact ⟨fun _ => ⟨hz, inferInstance⟩, fun _ _ _ => ⟨hs, inferInstance⟩⟩, by
  unfold claim2; intro Y _ _ X _ f hf g hg h hh k hk e
  funext x
  have h1 := hh (T2Quotient.mk x); have h2 := hk (T2Quotient.mk x)
  rw [dite_eq_left ⟨hf, inferInstance⟩] at h1; rw [dite_eq_left ⟨hg, inferInstance⟩] at h2
  rw [T2Quotient.lift_mk] at h1 h2
  rw [← h1, ← h2, e]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro I _ _ B hB D ⟨hD, hs⟩ P ⟨_, π, hπ, hp⟩
  have hle : JBBox D ≤ JBBox B := by rw [← BoxIntegral.Box.coe_subset_coe, JBBox_coe hD, JBBox_coe hB]; exact hs
  refine ⟨hD, π.restrict (JBBox D), fun A => ?_, hp.restrict hle⟩
  constructor
  · rintro ⟨⟨a, ha⟩, K, hK, rfl⟩
    obtain ⟨J, hJ, rfl⟩ := (hπ K).1 hK
    have hn : ((JBBox D : Set (I → ℝ)) ∩ (J : Set (I → ℝ))).Nonempty := ⟨a, by rw [JBBox_coe hD]; exact ha⟩
    obtain ⟨L, hL⟩ : ∃ L : BoxIntegral.Box I, (L : Set (I → ℝ)) = (JBBox D : Set (I → ℝ)) ∩ (J : Set (I → ℝ)) := by
      have k := BoxIntegral.Box.coe_inf (JBBox D : WithBot (BoxIntegral.Box I)) (J : WithBot (BoxIntegral.Box I))
      cases e : ((JBBox D : WithBot (BoxIntegral.Box I)) ⊓ (J : WithBot (BoxIntegral.Box I))) with
      | bot => rw [e] at k; exact absurd k.symm hn.ne_empty
      | coe L => rw [e] at k; exact ⟨L, k⟩
    exact ⟨L, (BoxIntegral.Prepartition.mem_restrict' _).2 ⟨J, hJ, hL⟩, by rw [hL, JBBox_coe hD]⟩
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨K, hK, e⟩ := (BoxIntegral.Prepartition.mem_restrict' _).1 hJ
    exact ⟨J.nonempty_coe, K, (hπ _).2 ⟨K, hK, rfl⟩, by rw [e, JBBox_coe hD]⟩⟩
theorem jbdist {ι : Type} [Fintype ι] {P : Set (Set (ι → ℝ))} {B B' : BoxIntegral.Box ι} (π : BoxIntegral.Prepartition B) (π' : BoxIntegral.Prepartition B')
    (h : ∀ A : Set (ι → ℝ), A ∈ P ↔ ∃ J ∈ π, (J : Set (ι → ℝ)) = A) (h' : ∀ A : Set (ι → ℝ), A ∈ P ↔ ∃ J ∈ π', (J : Set (ι → ℝ)) = A) : π.distortion = π'.distortion := by
  have : π.boxes = π'.boxes := by
    ext J
    have e : ∀ {C : BoxIntegral.Box ι} (ρ : BoxIntegral.Prepartition C), (∃ K ∈ ρ, (K : Set (ι → ℝ)) = J) ↔ J ∈ ρ :=
      fun ρ => ⟨fun ⟨K, hK, e⟩ => BoxIntegral.Box.injective_coe e ▸ hK, fun hJ => ⟨J, hJ, rfl⟩⟩
    exact (e π).symm.trans ((h J).symm.trans ((h' J).trans (e π')))
  unfold BoxIntegral.Prepartition.distortion; rw [this]
theorem jbdistval {ι : Type} [Fintype ι] {P : Set (Set (ι → ℝ))} {B : BoxIntegral.Box ι} (π : BoxIntegral.Prepartition B)
    (h : ∀ A : Set (ι → ℝ), A ∈ P ↔ ∃ J ∈ π, (J : Set (ι → ℝ)) = A) : JBPrepartDistortionOf P = π.distortion := by
  have H : ∃ (B : BoxIntegral.Box ι) (π : BoxIntegral.Prepartition B), ∀ A : Set (ι → ℝ), A ∈ P ↔ ∃ J ∈ π, (J : Set (ι → ℝ)) = A := ⟨B, π, h⟩
  unfold JBPrepartDistortionOf
  rw [dite_eq_left H, jbdist _ π H.choose_spec.choose_spec h]
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro I _ _ y hy z ⟨_, π, hπ⟩ s _ hs; exact ⟨hs, _, π, hπ⟩, by
  unfold claim4; rintro I _ _ B _ P ⟨_, π, hπ⟩ A hA _
  refine le_of_le_of_eq ?_ (jbdistval π hπ).symm
  obtain ⟨J, hJ, rfl⟩ := (hπ A).1 hA
  rw [JBBox_of]; exact_mod_cast π.distortion_le_of_mem hJ⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; assumption, by
  unfold claim5; intro I _ _ B hB P h
  exact ⟨hB, BoxIntegral.Prepartition.splitCenter (JBBox B), h, BoxIntegral.Prepartition.isPartition_splitCenter _⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro I _ _ y hy z; exact ⟨fun _ => hy, fun h => ⟨⟨_, BoxIntegral.Prepartition.splitCenter (JBBox y), h⟩, hy⟩⟩, by
  unfold claim6; intro I _ _ B hB P h
  refine (jbdistval (BoxIntegral.Prepartition.splitCenter (JBBox B)) h).trans ?_
  congr 1
  refine BoxIntegral.Prepartition.distortion_of_const _ (BoxIntegral.Prepartition.isPartition_splitCenter _).nonempty_boxes fun J hJ => ?_
  exact BoxIntegral.Box.distortion_eq_of_sub_eq_div (r := 2) (BoxIntegral.Prepartition.upper_sub_lower_of_mem_splitCenter hJ)⟩

end GapUnblockJB38.Proofs
