import GapDysonTransformSizes.Article

namespace GapDysonTransformSizes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,d,e,x⟩
  exact Finset.addDysonETransform.card e x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,a,d,e,x⟩
  exact Finset.mulDysonETransform.card e x⟩

end GapDysonTransformSizes.Proofs
