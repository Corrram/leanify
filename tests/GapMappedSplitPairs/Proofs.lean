import GapMappedSplitPairs.Article

namespace GapMappedSplitPairs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,g,⟨h⟩,G⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,g,⟨h⟩,G⟩
  exact IsColimit.desc_self _⟩

end GapMappedSplitPairs.Proofs
