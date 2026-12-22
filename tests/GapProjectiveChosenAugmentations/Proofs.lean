import GapProjectiveChosenAugmentations.Article

namespace GapProjectiveChosenAugmentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,X⟩
  infer_instance⟩

end GapProjectiveChosenAugmentations.Proofs
