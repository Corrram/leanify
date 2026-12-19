import GapKernelPairCoequalizers.Article

namespace GapKernelPairCoequalizers.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,X,Y,f,a,d,⟨k⟩,h⟩
  exact IsColimit.desc_self _⟩

end GapKernelPairCoequalizers.Proofs
