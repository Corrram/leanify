import GapSkewCoefficientChanges.Article

namespace GapSkewCoefficientChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact SkewPolynomial.update_zero_eq_erase x.1 x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x y
  change (x.1.update x.2 y).coeff x.2 = y
  rw [SkewPolynomial.coeff_update, Function.update_self]⟩

end GapSkewCoefficientChanges.Proofs
