import GapDeviceJE4.Article
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE4.Proofs
open GapDeviceJE4 Leanify.Types CategoryTheory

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

/- simplexdim -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro n hn i hi a b f hf; have := hf; exact_mod_cast SimplexCategory.len_le_of_mono (f := f)⟩
/- simplexord -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn; obtain ⟨k, rfl⟩ := je_nat hn; simp⟩
/- simplexcoface -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn i hi a b f; rintro ⟨h, e⟩; cases e; infer_instance⟩
/- simplexcodeg -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn i hi a b f; rintro ⟨h, e⟩; cases e; infer_instance⟩
/- simplexrev -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro n hn i hi a b f; ext x; change ((f.toOrderHom x.rev.rev).rev.rev : ℕ) = _; rw [Fin.rev_rev, Fin.rev_rev]⟩
/- simplexconst -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro i hi a b f g; rintro ⟨h, rfl⟩; rfl⟩
/- topsimplex -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro X Y f g h; rw [Nat.floor_zero] at h; subst h; ext y; have : Subsingleton (SimplexCategory.toTop.{0}.obj (SimplexCategory.mk 0)) := inferInstance
  exact @Subsingleton.elim _ this _ _⟩
/- stdzero -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro X Y f g h; rw [Nat.floor_zero] at h; subst h; exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
/- nondegiff -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X x _; unfold JESimplexDegenerateOf JESimplexNondegenerateOf; rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not]⟩
/- vertexnondeg -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro X ⟨X', m, s⟩ _ h; obtain rfl : m = 0 := by simpa [JESimplexOfDimOf] using h
  simp [JESimplexNondegenerateOf]⟩
/- vertexmono -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro X ⟨X', m, s⟩ _ h; obtain rfl : m = 0 := by simpa [JESimplexOfDimOf] using h
  exact ⟨fun a b _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
/- constcomp -/
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intro X Y f g y h; have h2 : y.2.1 = 0 := (by simpa [JESimplexOfDimOf] using h.2); exact ⟨h2, fun _ => h2⟩, by
  unfold claim11; rintro X Y f g ⟨Y', m, s⟩ ⟨h1, h2⟩ e; obtain rfl : Y' = Y := h1
  cases e; rfl⟩
/- relativeiso -/
theorem proof12 : obligation12 := ⟨by unfold meaningful12; je_m, by
  unfold claim12; intro n hn A X C _ _ _ R i hi hi'; rw [dite_eq_left hi]
  have := hi; have := hi'
  have : IsIso (SSetPair.of i).hom := hi'
  have : Limits.HasCoproducts.{0} C := inferInstance
  exact (HomologicalComplex.homologyFunctor C _ _).map_isZero (SSetPair.isZero_chainComplex (R := R) (P := SSetPair.of i))⟩
/- relativechains -/
theorem proof13 : obligation13 := ⟨by unfold meaningful13; je_m, by
  unfold claim13; intro n hn A X C _ _ _ R i hi hi'; rw [dite_eq_left hi]
  have := hi; have := hi'
  have : IsIso (SSetPair.of i).hom := hi'
  have : Limits.HasCoproducts.{0} C := inferInstance
  intro j; rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.homologyFunctor C _ _).map_isZero (SSetPair.isZero_chainComplex (R := R) (P := SSetPair.of i))⟩

end GapDeviceJE4.Proofs
