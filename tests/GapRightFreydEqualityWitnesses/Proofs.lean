import GapRightFreydEqualityWitnesses.Article

namespace GapRightFreydEqualityWitnesses.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive.RightFreyd

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,U,V,f,g,⟨h⟩⟩
  exact (homotopyOfEq f g h).comm⟩

end GapRightFreydEqualityWitnesses.Proofs
