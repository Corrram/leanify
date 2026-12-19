import GapExtendedComplexSplittings.Article

namespace GapExtendedComplexSplittings.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,S,q,j⟩
  exact (e.splittingExtend q j).f_r⟩

end GapExtendedComplexSplittings.Proofs
