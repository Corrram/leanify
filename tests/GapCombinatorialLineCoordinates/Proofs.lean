import GapCombinatorialLineCoordinates.Article

namespace GapCombinatorialLineCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,I,l,f⟩
  exact l.toSubspaceUnit_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,I,J,l,f,i,j⟩
  exact l.toSubspace_apply f (i,j)⟩

end GapCombinatorialLineCoordinates.Proofs
