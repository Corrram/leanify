import GapSemiadditiveLeftSums.Article

namespace GapSemiadditiveLeftSums.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,X,Y,⟨h⟩,f⟩
  exact (SemiadditiveOfBinaryBiproducts.isUnital_leftAdd X Y).left_id f⟩

end GapSemiadditiveLeftSums.Proofs
