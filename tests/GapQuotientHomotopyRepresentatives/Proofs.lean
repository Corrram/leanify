import GapQuotientHomotopyRepresentatives.Article

namespace GapQuotientHomotopyRepresentatives.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomotopyCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,f,n⟩
  exact (homotopyOutMap f).comm n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,f,g,⟨w⟩,n⟩
  exact ((homotopyOfEq f g w).symm).comm n⟩

end GapQuotientHomotopyRepresentatives.Proofs
