import GapRepresentedClassifierComparisons.Article

namespace GapRepresentedClassifierComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨y⟩,X,h,⟨k⟩⟩
  exact (h.isoΩ₀).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨y⟩,X,h,⟨k⟩⟩
  exact h.classifier.mono_truth⟩

end GapRepresentedClassifierComparisons.Proofs
