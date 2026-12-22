import GapWittCoordinatePolynomials.Article

namespace GapWittCoordinatePolynomials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, p, ⟨hp⟩, f, n⟩
  exact map_wittStructureInt p f n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, p, hp, n⟩
  exact bind₁_xInTermsOfW_wittPolynomial p R n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p, ⟨hp⟩, n⟩
  exact WittVector.bind₁_onePoly_wittPolynomial (p := p) n⟩

end GapWittCoordinatePolynomials.Proofs
