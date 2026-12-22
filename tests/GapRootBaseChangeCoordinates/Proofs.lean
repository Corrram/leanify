import GapRootBaseChangeCoordinates.Article

namespace GapRootBaseChangeCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,f,g,⟨h⟩,x⟩
  exact (AdjoinRoot.tensorAlgEquiv f g h).apply_symm_apply x⟩

end GapRootBaseChangeCoordinates.Proofs
