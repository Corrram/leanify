import GapLocalizationAndSplitPresentations.Article

namespace GapLocalizationAndSplitPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,u,⟨h⟩,x⟩
  exact (IsLocalization.Away.mvPolynomialQuotientEquiv S u).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,⟨h⟩,x⟩
  exact (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum R S).symm_apply_apply x⟩

end GapLocalizationAndSplitPresentations.Proofs
