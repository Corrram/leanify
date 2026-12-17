import GapUnblockJB33.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB33.Proofs
open GapUnblockJB33 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro I _ X _ _ _ _ _ U p i ⟨q, hq, hw⟩ hU
  have : U i = (q i) ⁻¹' Set.Iio 1 := by ext v; rw [hU, ← hq]; rfl
  rw [this]; exact isOpen_Iio.preimage (hw.continuous_seminorm i)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro I _ _ B _ f ⟨hB, h⟩; exact ⟨hB, h.mono BoxIntegral.IntegrationParams.henstock_le_riemann⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro I _ _ B _ f ⟨hB, h⟩; exact ⟨hB, h.mono BoxIntegral.IntegrationParams.henstock_le_mcShane⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro I _ _ B _ f ⟨hB, h⟩; exact ⟨⟨hB, h⟩, hB, h.mono BoxIntegral.IntegrationParams.henstock_le_riemann⟩, by
  unfold claim3; rintro I _ _ B _ f ⟨hB, h⟩
  exact (h.hasIntegral.mono BoxIntegral.IntegrationParams.henstock_le_riemann).integral_eq.symm⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro I _ _ B _ f D ⟨hD, hs⟩ ⟨hB, h⟩
  refine ⟨hD, h.to_subbox ?_⟩
  rw [← BoxIntegral.Box.coe_subset_coe, JBBox_coe hD, JBBox_coe hB]; exact hs⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I _ _ f T h; simp [BoxIntegral.integralSum, h]⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro X _ _ _ _ _ y h z _ s _; exact h, by
  unfold claim6; rintro X _ _ _ _ _ m h K hK μ ⟨c, hc, hr⟩ rfl
  have H : JBContentOf m := h
  rw [dite_eq_left H]
  have s := Classical.choose_spec H
  generalize Classical.choose H = d at s ⊢
  have e : ∀ L : TopologicalSpace.Compacts X, d L = c L := fun L => (s L).symm.trans (hc L)
  have hd : d.ContentRegular := by intro L; simp only [e]; exact @hr L
  exact (d.measure_eq_content_of_regular hd ⟨K, hK⟩).trans (s ⟨K, hK⟩).symm⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X C m ⟨c, hc⟩ A hA B ⟨hB, hs⟩ h
  rw [← hc A hA, ← hc B hB]; exact MeasureTheory.addContent_mono h hA hB hs⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro X C m - A hA B ⟨hB, hAB⟩ h ⟨c, hc, hs⟩
  rw [← hc A hA, ← hc B hB, ← hc _ hAB]
  have e : (⋃ i : ℕ, (if i = 0 then A else if i = 1 then B else ∅)) = A ∪ B := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩; split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr hi
      · exact hi.elim
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  have := hs (f := fun i : ℕ => if i = 0 then A else if i = 1 then B else ∅) (fun i => by split_ifs; exacts [hA, hB, h.empty_mem]) (by rw [e]; exact hAB)
  rw [e] at this
  refine this.trans ?_
  rw [tsum_eq_sum (s := {0, 1}) (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2])]
  simp⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro X D ⟨d, hd⟩ A hA B hB h
  refine (hd _).1 (d.has_union ((hd _).2 hA) ((hd _).2 hB) (Set.disjoint_iff_inter_eq_empty.2 (h.trans ?_)))
  ext; exact ⟨fun k => k trivial, fun k => k.elim⟩⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro X d - x y z ⟨m, hm, hu⟩ h
  have h1 := hu.le_sup' x y z
  have h2 := hu.le_sup' y x z
  rw [m.symm y x] at h2
  rw [hm, hm, hm] at h1 h2
  rw [max_eq_right h.le] at h1
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h (not_lt.2 h3)
  · exact le_antisymm h1 h3⟩
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; intro _ _ G _ s _ _ h
  have : Subgroup.closure s = ⊤ := by ext v; exact h v
  exact ⟨⟨this, fun _ => this⟩, fun _ => this⟩, by
  unfold claim11; rintro _ _ G _ S g h H ⟨rfl, rfl⟩
  have : Subgroup.closure S = ⊤ := by ext v; exact H v
  rw [dite_eq_left this, dite_eq_left this, dite_eq_left this]
  exact map_mul_le_add _ g h⟩

end GapUnblockJB33.Proofs
