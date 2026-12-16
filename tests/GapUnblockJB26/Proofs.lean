import GapUnblockJB26.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB26.Proofs
open GapUnblockJB26 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro _ ⟨k, rfl⟩ X _ _ C K _
  refine ⟨Topology.RelCWComplex.skeletonLT K.space ((k + 1 : ℕ) : ℕ∞), ?_⟩
  rw [Topology.RelCWComplex.coe_skeletonLT]
  have h : ∀ m : ℕ, ((m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞)) ↔ ((m : ℝ) ≤ (k : ℝ)) := fun m => by
    rw [Nat.cast_lt, Nat.lt_succ_iff, Nat.cast_le]
  simp only [h]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro m _ n hn X _ _ C K _ A hA B hB q hq
  rw [hB]; rw [hA] at hq
  simp only [Set.mem_union, Set.mem_iUnion] at hq ⊢
  rcases hq with h | ⟨i, hi, j, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hi.trans hn.2, j, h⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ C K hK A hA
  ext a
  refine (hA a).trans ⟨?_, fun h => absurd trivial h⟩
  rintro (h | h)
  · exact absurd (hK.2 ▸ h : a ∈ (∅ : Set X)) (Set.notMem_empty a)
  · simp only [Set.mem_iUnion] at h
    obtain ⟨m, hm, _⟩ := h; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro n _ X _ _ C K _ e _ A hA ⟨k, rfl, i, h⟩ p hp
  rw [hA]; simp only [Set.mem_union, Set.mem_iUnion]
  refine Or.inr ⟨k, le_rfl, i, ?_⟩
  rcases h with h | h
  · exact Topology.RelCWComplex.openCell_subset_closedCell k i (h ▸ hp)
  · exact h ▸ hp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X _ _ C K _ t ⟨S, rfl⟩; exact S.closed'⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ _ C K ⟨rfl, _⟩ t ⟨S, rfl⟩ a ha; exact S.subset_complex ha⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; exact fun _ _ _ _ _ h _ _ => h, by
  unfold claim6; intro X _ _ _ z h μ hμ ν hν U hU
  rw [hμ, hν, dite_eq_left (show JBContentOf z from h)]
  have hs := Classical.choose_spec h
  refine ((Classical.choose h).outerMeasure_of_isOpen U hU).trans ?_
  refine le_antisymm (iSup₂_le fun K hK => ?_) (iSup_le fun K => iSup₂_le fun hK hKU => ?_)
  · rw [← hs K]; exact le_iSup_of_le (K : Set X) (le_iSup₂_of_le K.isCompact hK le_rfl)
  · exact (hs ⟨K, hK⟩).le.trans (le_iSup₂_of_le (⟨K, hK⟩ : TopologicalSpace.Compacts X) hKU le_rfl)⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; exact fun _ _ _ _ h _ _ => h, by
  unfold claim7; intro X _ _ z h μ hμ K hK
  rw [hμ, dite_eq_left (show JBContentOf z from h)]
  exact (Classical.choose_spec h ⟨K, hK⟩).le.trans ((Classical.choose h).le_outerMeasure_compacts ⟨K, hK⟩)⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro E _ _ A B C hC D hD h b hb; rw [hC]; rw [hD] at hb; exact fun x hx => hb x (h x hx)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro E _ _ A
  have e : {y : E | ∀ x ∈ A, 0 ≤ Inner.inner ℝ x y} = ⋂ x ∈ A, {y : E | 0 ≤ Inner.inner ℝ x y} := by ext; simp
  refine ⟨?_, ?_⟩
  · rw [e]; exact isClosed_biInter fun x _ => isClosed_le continuous_const (continuous_const.inner continuous_id)
  · intro x hx y hy a b ha hb _ z hz
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hx z hz)) (mul_nonneg hb (hy z hz))⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro I X _ U ρ x ⟨p, hp⟩ hs
  obtain ⟨i, hi⟩ := p.exists_pos (Set.mem_univ x)
  exact ⟨i, hs i (subset_tsupport _ (by rw [Function.mem_support, ← hp]; exact hi.ne'))⟩⟩
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; exact fun _ _ _ _ _ _ s hs _ _ => hs, by
  unfold claim11; rintro X _ K A hA ⟨e, he⟩
  obtain ⟨n, hn⟩ := e.exists_superset_of_isCompact hA
  exact ⟨n, ⟨n, rfl⟩, fun a ha => by rw [← he n]; exact hn ha⟩⟩

end GapUnblockJB26.Proofs
