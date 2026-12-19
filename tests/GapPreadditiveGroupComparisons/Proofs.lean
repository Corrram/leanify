import GapPreadditiveGroupComparisons.Article

namespace GapPreadditiveGroupComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,m,⟨h⟩⟩
  exact (Preadditive.commGrpEquivalenceAux (C := C)).hom_inv_id⟩

end GapPreadditiveGroupComparisons.Proofs
