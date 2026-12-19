import GapRepresentableSectionLegs.Article

namespace GapRepresentableSectionLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,X,a,k⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,X,a,k⟩
  rfl⟩

end GapRepresentableSectionLegs.Proofs
