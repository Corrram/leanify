import GapResolutions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapResolutions.Proofs
open GapResolutions Leanify.Types CategoryTheory

theorem natural_index {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩

section
variable {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroMorphisms C]
theorem pterm (P : JFHProjectiveResolutionOf C) (n : ℝ) : Projective (JFHProjectiveResolutionTermOf P n) := P.2.projective _
theorem iterm (P : JFHInjectiveResolutionOf C) (n : ℝ) : Injective (JFHInjectiveResolutionTermOf P n) := P.2.injective _
theorem pmap (P : JFHProjectiveResolutionOf C) : Epi (JFHProjectiveResolutionMapOf P) := inferInstanceAs (Epi (P.2.π.f 0))
theorem imap (P : JFHInjectiveResolutionOf C) : Mono (JFHInjectiveResolutionMapOf P) := inferInstanceAs (Mono (P.2.ι.f 0))
end
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply pmap⟩

theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; first | assumption | exact natural_index (by assumption), by
  unfold claim1
  intros
  apply pterm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  apply imap⟩

theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; first | assumption | exact natural_index (by assumption), by
  unfold claim3
  intros
  apply iterm⟩

end GapResolutions.Proofs
