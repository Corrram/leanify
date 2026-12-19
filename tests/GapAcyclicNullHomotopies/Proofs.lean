import GapAcyclicNullHomotopies.Article

namespace GapAcyclicNullHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,⟨w⟩,⟨h⟩,f,n⟩
  exact (CochainComplex.IsKProjective.homotopyZero f h).comm n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,⟨w⟩,⟨h⟩,f,n⟩
  exact (CochainComplex.IsKInjective.homotopyZero f h).comm n⟩

end GapAcyclicNullHomotopies.Proofs
