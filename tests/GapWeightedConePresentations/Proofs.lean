import GapWeightedConePresentations.Article

namespace GapWeightedConePresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,W,X,a,⟨h⟩,k,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,W,a,h⟩
  exact IsLimit.lift_self _⟩

end GapWeightedConePresentations.Proofs
