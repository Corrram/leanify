import GapPolynomialSubstitution.Article

namespace GapPolynomialSubstitution.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X u f h
  rw [h, MvPolynomial.bind₁_X_left]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X u
  exact MvPolynomial.bind₁_X_right id u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X u f h
  rw [h, MvPolynomial.bind₂_C_left]
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X u
  exact MvPolynomial.bind₂_C_right (RingHom.id _) u⟩

end GapPolynomialSubstitution.Proofs
