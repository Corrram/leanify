import GapUnblockJA84.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA84.Proofs
open GapUnblockJA84 Leanify.Types

open Classical in
/-- The transfer of the definitions, with its values on `P`. -/
theorem transfer {G : Type} [Group G] [Finite G] {P N C : Set G} (hP : JAIsSylowOf P) (hN : ∀ t, t ∈ N ↔ t ∈ normalizerOf P)
    (hC : ∀ t, t ∈ C ↔ t ∈ Set.centralizer P) (h : ∀ m ∈ N, m ∈ C) : JATransferSylowDomOf P ∧ ∃ φ : G →* G, (∀ g, JATransferSylowOf g P = φ g) ∧
      (∀ g ∈ P, φ g = g ^ ⌊indexIn Set.univ P⌋₊) ∧ ∀ g ∈ P, φ g = 1 → g = 1 := by
  have t : JATransferSylowDomOf P := by
    obtain ⟨p, hp, Q, rfl⟩ := hP
    refine ⟨p, hp, Q, ‹_›, rfl, fun x hx => ?_⟩
    exact (hC x).1 (h x ((hN x).2 (Subgroup.mem_normalizer_iff.1 hx)))
  refine ⟨t, ?_⟩
  have := t.choose_spec.choose; have hf := t.choose_spec.choose_spec.choose_spec.choose
  have hQ := t.choose_spec.choose_spec.choose_spec.choose_spec.1
  refine ⟨((t.choose_spec.choose_spec.choose : Subgroup G).subtype).comp (MonoidHom.transferSylow t.choose_spec.choose_spec.choose t.choose_spec.choose_spec.choose_spec.choose_spec.2),
    fun g => dite_eq_left t, fun g hg => ?_, fun g hg h1 => ?_⟩
  · rw [← hQ] at hg
    have e := MonoidHom.transferSylow_eq_pow _ t.choose_spec.choose_spec.choose_spec.choose_spec.2 g hg
    rw [MonoidHom.comp_apply, e]
    have hi : indexIn Set.univ P = ((t.choose_spec.choose_spec.choose : Subgroup G).index : ℝ) := by
      rw [indexIn, Subgroup.closure_univ, Subgroup.relIndex_top_right]
      conv_lhs => rw [← hQ]
      rw [Subgroup.closure_eq]
    rw [hi, Nat.floor_natCast]; rfl
  · rw [← hQ] at hg
    have hk : g ∈ (MonoidHom.transferSylow _ t.choose_spec.choose_spec.choose_spec.choose_spec.2).ker := MonoidHom.mem_ker.2 (Subtype.ext h1)
    exact Subgroup.disjoint_def.1 (MonoidHom.ker_transferSylow_disjoint _ t.choose_spec.choose_spec.choose_spec.choose_spec.2 _ (Sylow.isPGroup' _)) hk hg
theorem closureE {K L : Type} [Field K] [Field L] [Algebra K L] [hG : IsGalois K L] (S : Set L) [hS : Finite S] :
    JAGaloisClosureOf (β := K) S = ((FiniteGaloisIntermediateField.adjoin K S).toIntermediateField : Set L) :=
  dite_eq_left (⟨hG, hS⟩ : ∃ _ : IsGalois K L, S.Finite)

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro G _ _ P hP N hN C hC _ _ _ _ h; have t := (transfer hP hN hC h).1; exact ⟨⟨t, fun _ => t⟩, fun _ => t⟩, by
  unfold claim0; intro G _ _ P hP N hN C hC a b g k h ⟨ha, hb⟩
  obtain ⟨-, φ, hφ, -, -⟩ := transfer hP hN hC h
  rw [← ha, ← hb]; refine (hφ _).trans ((map_mul φ g k).trans ?_); exact congrArg₂ _ (hφ g).symm (hφ k).symm⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro G _ _ P hP N hN C hC g hg n
  refine ⟨⟨⟨⊤, by simp⟩, ?_⟩, fun hn h => ⟨(transfer hP hN hC h).1, ?_⟩⟩
  · obtain ⟨p, hp, Q, hQ⟩ := hP; exact ⟨Q, hQ⟩
  · have hn : Leanify.Prelude.isNat n := ⟨_, hn.symm⟩
    exact ⟨hn, hn⟩, by
  unfold claim1; intro G _ _ P hP N hN C hC g hg n hn h
  obtain ⟨-, φ, hφ, hp, -⟩ := transfer hP hN hC h
  rw [hn]; exact (hφ g).trans (hp g hg)⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro G _ _ P hP N hN C hC _ _ h; exact (transfer hP hN hC h).1, by
  unfold claim2; intro G _ _ P hP N hN C hC g hg h h1
  obtain ⟨-, φ, hφ, -, hk⟩ := transfer hP hN hC h
  exact hk g hg ((hφ g).symm.trans h1)⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro K _ L _ _ hG S hS _ _; exact ⟨hG, hS⟩, by
  unfold claim3; intro K _ L _ _ hG S hS F hF p hp; have := hS.to_subtype; refine (hF p).2 ?_; change p ∈ JAGaloisClosureOf _; rw [closureE]; exact FiniteGaloisIntermediateField.subset_adjoin K S hp⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro K _ L _ _ hG S hS _ _; exact ⟨hG, hS⟩, by
  unfold claim4; intro K _ L _ _ hG S hS F hF σ hσ x hx
  have := hS.to_subtype; obtain ⟨⟨φ, rfl⟩, -⟩ := hσ
  obtain rfl := (Set.ext hF).trans (closureE (K := K) S)
  have := (FiniteGaloisIntermediateField.adjoin K S).isGalois.to_normal
  exact IntermediateField.normal_iff_forall_map_le.1 this φ ⟨x, hx, rfl⟩⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro K _ L _ _ hG S hS T hT _ _ _ _; exact ⟨⟨hG, hT⟩, hG, hS⟩, by
  unfold claim5; intro K _ L _ _ hG S hS T hT σ hσ h q
  obtain ⟨⟨φ, rfl⟩, -⟩ := hσ; obtain rfl := Set.ext h
  have := hS.to_subtype; have := hT.to_subtype
  refine iff_of_eq (congrArg (q ∈ ·) ((closureE (K := K) _).trans (Eq.trans ?_ (closureE (K := K) S).symm)))
  rw [FiniteGaloisIntermediateField.adjoin_map]⟩

end GapUnblockJA84.Proofs
