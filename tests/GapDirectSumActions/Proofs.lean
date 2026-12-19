import GapDirectSumActions.Article

namespace GapDirectSumActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,I,f,z,x,y⟩
  exact map_add (Representation.directSum (V := fun _ : I => M) f z) x y⟩

end GapDirectSumActions.Proofs
