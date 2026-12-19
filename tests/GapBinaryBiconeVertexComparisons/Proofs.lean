import GapBinaryBiconeVertexComparisons.Article

namespace GapBinaryBiconeVertexComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,X,Y,a,d,e,h,k,l,m⟩
  exact (BinaryBicones.ext e h k l m).hom_inv_id⟩

end GapBinaryBiconeVertexComparisons.Proofs
