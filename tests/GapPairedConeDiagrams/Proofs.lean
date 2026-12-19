import GapPairedConeDiagrams.Article

namespace GapPairedConeDiagrams.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a,d,k⟩
  exact CategoryTheory.Functor.map_id _ _⟩

end GapPairedConeDiagrams.Proofs
