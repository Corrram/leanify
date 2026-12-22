import GapCocycleLifts.Article

namespace GapCocycleLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,X,⟨s⟩,i,y,x,⟨h⟩⟩
  exact groupCohomology.iCocycles_mk (A := X.X₁) x _⟩

end GapCocycleLifts.Proofs
