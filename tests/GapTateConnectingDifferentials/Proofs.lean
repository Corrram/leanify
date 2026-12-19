import GapTateConnectingDifferentials.Article

namespace GapTateConnectingDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,t,x,y⟩
  exact map_add ((tateComplexConnectData A).d₀.hom) x y⟩

end GapTateConnectingDifferentials.Proofs
