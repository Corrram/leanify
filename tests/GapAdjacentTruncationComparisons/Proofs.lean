import GapAdjacentTruncationComparisons.Article

namespace GapAdjacentTruncationComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,t,n⟩
  exact (t.triangleLEGEIsoTriangleLTGE n (n+1) rfl).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,t,n⟩
  exact (t.triangleLEGTIsoTriangleLEGE n (n+1) rfl).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,t,l,n⟩
  exact (t.truncGELEIsoTruncGELT l n (n+1) rfl).hom_inv_id⟩

end GapAdjacentTruncationComparisons.Proofs
