import GapSquareZeroDifferentials.Article

namespace GapSquareZeroDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,g,⟨h⟩,⟨k⟩,x⟩
  exact DFunLike.congr_fun (retractionOfSectionOfKerSqZero_comp_kerToTensor g h k) x⟩

end GapSquareZeroDifferentials.Proofs
