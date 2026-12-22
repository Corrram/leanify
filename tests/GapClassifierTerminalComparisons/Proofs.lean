import GapClassifierTerminalComparisons.Article

namespace GapClassifierTerminalComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,k⟩
  exact (Subobject.Classifier.isTerminalΩ₀ (c := k)).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨y⟩,X,h,A⟩
  exact h.isTerminalΩ₀.hom_ext _ _⟩

end GapClassifierTerminalComparisons.Proofs
