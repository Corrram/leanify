import GapWedgeVertexComparisons.Article

namespace GapWedgeVertexComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a,d,e,h⟩
  exact (Wedge.ext e h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,a,d,e,h⟩
  exact (Cowedge.ext e h).inv_hom_id⟩

end GapWedgeVertexComparisons.Proofs
