import GapUniversalFactorizationComparisons.Article

namespace GapUniversalFactorizationComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,m,k,p,x⟩
  exact (MvPolynomial.universalFactorizationMapLiftEquiv R S (m+k) m k rfl p).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,m,k⟩
  exact MvPolynomial.universalFactorizationMapPresentation_jacobian R (m+k) m k rfl⟩

end GapUniversalFactorizationComparisons.Proofs
