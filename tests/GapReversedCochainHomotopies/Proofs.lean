import GapReversedCochainHomotopies.Article

namespace GapReversedCochainHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f,g,h⟩
  exact (CochainComplex.homotopyOpEquiv (f := f) (g := g)).symm_apply_apply h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,f,g,x⟩
  exact (CochainComplex.homotopyOpEquiv (f := f) (g := g)).symm_apply_apply x⟩

end GapReversedCochainHomotopies.Proofs
