import GapCombinedPullbackDiagrams.Article

namespace GapCombinedPullbackDiagrams.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,G,H,f,g,a,h⟩
  exact IsLimit.lift_self _⟩

end GapCombinedPullbackDiagrams.Proofs
