import GapInternalProjectiveRetracts.Article

namespace GapInternalProjectiveRetracts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,n,X,Y,r,⟨h⟩⟩
  exact isInternallyProjective.prop_of_retract r h⟩

end GapInternalProjectiveRetracts.Proofs
