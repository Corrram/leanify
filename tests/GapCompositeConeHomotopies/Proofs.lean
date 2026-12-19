import GapCompositeConeHomotopies.Article

namespace GapCompositeConeHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,K,L,M,f,g⟩
  exact (MappingConeCompHomotopyEquiv.homotopyInvHomId f g).zero⟩

end GapCompositeConeHomotopies.Proofs
