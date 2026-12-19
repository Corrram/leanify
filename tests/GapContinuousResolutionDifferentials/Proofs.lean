import GapContinuousResolutionDifferentials.Article

namespace GapContinuousResolutionDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,A,n,x⟩
  let C := TopRep.resolution A
  exact congrArg (fun f : Quiver.Hom (C.X n) (C.X (n+2)) => f.hom x) (C.d_comp_d n (n+1) (n+2))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,A,n,x⟩
  let C := TopRep.resolution' A
  exact congrArg (fun f : Quiver.Hom (C.X n) (C.X (n+2)) => f.hom x) (C.d_comp_d n (n+1) (n+2))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,t,⟨a⟩,A,n,x,y⟩
  exact map_add ((TopRep.resolution'd A n).hom) x y⟩

end GapContinuousResolutionDifferentials.Proofs
