import GapPolynomialPresentations.Article

namespace GapPolynomialPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, a, I, x, ⟨h⟩, p⟩
  exact h.aevalEquiv.symm_apply_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, a, I, x, s, ⟨h⟩, p⟩
  exact h.aevalEquiv.symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, a, x, ⟨h⟩, p⟩
  exact (Polynomial.algEquivOfTranscendental R x h).symm_apply_apply p⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, A, a, x, ⟨h⟩, p⟩
  exact (Polynomial.Bivariate.Transcendental.algEquivAdjoin h).symm_apply_apply p⟩

end GapPolynomialPresentations.Proofs
