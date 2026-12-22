import GapUniversalHomComparisons.Article

namespace GapUniversalHomComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,⟨h⟩,X⟩
  exact (limit.homIso F X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,⟨h⟩,X⟩
  exact (colimit.homIso F X).inv_hom_id⟩

end GapUniversalHomComparisons.Proofs
