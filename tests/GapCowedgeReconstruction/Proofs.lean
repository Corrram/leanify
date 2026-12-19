import GapCowedgeReconstruction.Article

namespace GapCowedgeReconstruction.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a,k⟩
  rfl⟩

end GapCowedgeReconstruction.Proofs
