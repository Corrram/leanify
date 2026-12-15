import GapCatJD8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD8.Proofs
open GapCatJD8 Leanify.Types CategoryTheory

/- squaremono -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ S ⟨h1, h2⟩
  have h1' : Mono S.f₁₂ := h1
  have h2' : Mono S.f₂₄ := h2
  have h : Mono (S.f₁₃ ≫ S.f₃₄) := by rw [← S.fac]; exact mono_comp _ _
  exact mono_of_mono S.f₁₃ S.f₃₄⟩
/- squareepi -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ S ⟨h1, h2⟩
  have h1' : Epi S.f₁₃ := h1
  have h2' : Epi S.f₃₄ := h2
  have h : Epi (S.f₁₂ ≫ S.f₂₄) := by rw [S.fac]; exact epi_comp _ _
  exact epi_of_epi S.f₁₂ S.f₂₄⟩
/- squareflip -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rfl⟩
/- squarepb -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ S ⟨h1, h2⟩
  have h1' : Mono S.f₂₄ := h1
  exact Square.IsPullback.mono_f₁₃ h2⟩
/- squarepo -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ S ⟨h1, h2⟩
  have h1' : Epi S.f₁₃ := h1
  exact Square.IsPushout.epi_f₂₄ h2⟩
/- squarepbflip -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ S h
  exact Square.IsPullback.flip h⟩
/- squaremap -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ D _ F h
  refine ⟨fun {X Y} f g e => ?_⟩
  apply Square.hom_ext
  · exact h.map_injective (congrArg Square.Hom.τ₁ e)
  · exact h.map_injective (congrArg Square.Hom.τ₂ e)
  · exact h.map_injective (congrArg Square.Hom.τ₃ e)
  · exact h.map_injective (congrArg Square.Hom.τ₄ e)⟩

end GapCatJD8.Proofs
