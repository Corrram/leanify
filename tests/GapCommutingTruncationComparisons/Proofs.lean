import GapCommutingTruncationComparisons.Article

namespace GapCommutingTruncationComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,l,n⟩
  exact (t.truncGELEIsoLEGE l n).hom_inv_id⟩

end GapCommutingTruncationComparisons.Proofs
