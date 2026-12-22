import GapUniversalPolynomialFactors.Article

namespace GapUniversalPolynomialFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact congrArg (Sigma.mk x) (Polynomial.UniversalFactorizationRing.factor₁_mul_factor₂ x.m x.k rfl x.p)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact congrArg (Sigma.mk x) (Polynomial.UniversalCoprimeFactorizationRing.factor₁_mul_factor₂ x.m x.k rfl x.p)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  exact Polynomial.UniversalCoprimeFactorizationRing.isCoprime_factor₁_factor₂ x.m x.k rfl x.p⟩

end GapUniversalPolynomialFactors.Proofs
