import GapFrobeniusLocalMaps.Article

namespace GapFrobeniusLocalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,Q,⟨q⟩,⟨h⟩,x⟩
  exact h.localize_algebraMap x⟩

end GapFrobeniusLocalMaps.Proofs
