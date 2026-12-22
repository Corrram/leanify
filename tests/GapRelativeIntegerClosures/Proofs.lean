import GapRelativeIntegerClosures.Article

namespace GapRelativeIntegerClosures.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,A,m,u,v,⟨h⟩,⟨k⟩,x⟩
  exact (NumberField.RingOfIntegers.algEquiv R S A).symm_apply_apply x⟩

end GapRelativeIntegerClosures.Proofs
