import GapHomotopyEquivalenceComparisons.Article

namespace GapHomotopyEquivalenceComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomotopyCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,h⟩
  exact (isoOfHomotopyEquiv h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,h⟩
  exact (isoOfHomotopyEquiv (homotopyEquivOfIso (C := K) (D := L) h)).inv_hom_id⟩

end GapHomotopyEquivalenceComparisons.Proofs
