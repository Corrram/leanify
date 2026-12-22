import GapSplittingFieldRealizations.Article

namespace GapSplittingFieldRealizations.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,f,x⟩
  exact (Polynomial.SplittingField.algEquivSplittingFieldAux f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,b,f,⟨h⟩,x⟩
  exact (Polynomial.IsSplittingField.algEquiv L f).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,L,l,b,f,⟨h⟩,x⟩
  exact (Polynomial.SplittingField.lift f h).commutes x⟩

end GapSplittingFieldRealizations.Proofs
