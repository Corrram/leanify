import GapContinuousCocycleClasses.Article

namespace GapContinuousCocycleClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,A,n,x,y⟩
  exact map_add (ContinuousCohomology.π A n).hom x y⟩

end GapContinuousCocycleClasses.Proofs
