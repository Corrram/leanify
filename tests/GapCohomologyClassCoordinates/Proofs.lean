import GapCohomologyClassCoordinates.Article

namespace GapCohomologyClassCoordinates.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,n,x⟩
  exact (CohomologyClass.homAddEquiv (K := K) (L := L) (n := n)).symm_apply_apply x⟩

end GapCohomologyClassCoordinates.Proofs
