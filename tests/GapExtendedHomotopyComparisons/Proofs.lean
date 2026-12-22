import GapExtendedHomotopyComparisons.Article

namespace GapExtendedHomotopyComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,L,f,g,⟨h⟩,x⟩
  exact (Homotopy.extendEquiv (f := f) (g := g) e).symm_apply_apply x⟩

end GapExtendedHomotopyComparisons.Proofs
