import GapUnblockJB19.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB19.Proofs
open GapUnblockJB19 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso topToCompHaus f⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact fun S => (CompHaus.epi_iff_surjective _).1 (CompHaus.presentation.epi_π S)⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact fun S => (Profinite.epi_iff_surjective _).1 (Profinite.presentation.epi_π S)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ _ _ h; exact h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ Y _ f h; exact h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ Y _ f h; exact h⟩

end GapUnblockJB19.Proofs
