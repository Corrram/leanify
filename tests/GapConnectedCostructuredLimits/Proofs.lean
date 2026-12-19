import GapConnectedCostructuredLimits.Article

namespace GapConnectedCostructuredLimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,K,B,F,k⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,K,B,F,a,h,⟨k⟩⟩
  exact IsLimit.lift_self _⟩

end GapConnectedCostructuredLimits.Proofs
