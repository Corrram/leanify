import GapPolynomialCounits.Article

namespace GapPolynomialCounits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact MvPolynomial.counit_X x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact MvPolynomial.counitNat_X x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  exact congrArg (Sigma.mk x.1) (funext fun i => MvPolynomial.mkDerivationₗ_X x.2 i)⟩

end GapPolynomialCounits.Proofs
