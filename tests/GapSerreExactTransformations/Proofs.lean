import GapSerreExactTransformations.Article

namespace GapSerreExactTransformations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,P,⟨p⟩,L,F,G,⟨h⟩,⟨k⟩,f⟩
  exact (ObjectProperty.SerreClassLocalization.fullyFaithfulWhiskeringLeft L P C).preimage_map f⟩

end GapSerreExactTransformations.Proofs
