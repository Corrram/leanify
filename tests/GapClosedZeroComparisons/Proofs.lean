import GapClosedZeroComparisons.Article

namespace GapClosedZeroComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,n,⟨z⟩,X⟩
  exact ((equivPUnit (C := C) : C ≌ Discrete PUnit.{1}).unitIso.app X).hom_inv_id⟩

end GapClosedZeroComparisons.Proofs
