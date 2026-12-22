import GapTruncationNaturalitySquares.Article

namespace GapTruncationNaturalitySquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,L,⟨h⟩,f⟩
  exact (e.πTruncGENatTrans C).naturality f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,I,J,s,t,e,K,L,⟨h⟩,f⟩
  exact (e.ιTruncLENatTrans C).naturality f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,I,J,s,t,e,K,L,⟨h⟩,f⟩
  exact (e.restrictionToTruncGE'NatTrans C).naturality f⟩

end GapTruncationNaturalitySquares.Proofs
