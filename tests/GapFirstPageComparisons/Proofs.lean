import GapFirstPageComparisons.Article

namespace GapFirstPageComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,d,r,E,i⟩
  exact ((SpectralSequence.pageHomologyNatIso C d r r (r+1) i rfl le_rfl).app E).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,d,r,E,i,⟨s,h⟩⟩
  exact (E.pageXIsoOfEq i r s h le_rfl).hom_inv_id⟩

end GapFirstPageComparisons.Proofs
