import GapDeviceJE2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE2.Proofs
open GapDeviceJE2 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact ⟨0, by simp⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

/- coskeletal -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro n hn C _ X Y f hf hX
  have := hf
  exact ⟨(Functor.isRightKanExtension_iff_of_iso₂ (𝟙 _) (𝟙 _) (Functor.isoWhiskerLeft (SimplexCategory.Truncated.inclusion ⌊n⌋₊).op (asIso (C := SimplexCategoryᵒᵖ ⥤ C) f)) (asIso (C := SimplexCategoryᵒᵖ ⥤ C) f) (by simp)).1 hX.1⟩⟩
/- altdeg -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn C _ _ X K _; rintro rfl; exact ⟨Iso.refl _⟩⟩
/- mooremono -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ X _ _; exact (AlgebraicTopology.DoldKan.splitMonoInclusionOfMooreComplexMap X).mono⟩
/- moorenorm -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ X K _; rintro rfl; exact ⟨(CategoryTheory.Abelian.DoldKan.comparisonN.app X).symm⟩⟩
/- doldkanunit -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _ X K _; rintro rfl; exact ⟨(CategoryTheory.Abelian.DoldKan.equivalence.unitIso.app X).symm⟩⟩
/- doldkancounit -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ _ X K _; rintro rfl; exact ⟨CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app K⟩⟩
/- mooreproj -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ X K L i p; rintro ⟨h1, h2⟩; cases h1; cases h2; exact (AlgebraicTopology.DoldKan.splitMonoInclusionOfMooreComplexMap X).id⟩

end GapDeviceJE2.Proofs
