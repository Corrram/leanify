import GapPushoutEqualizerMap.Article

namespace GapPushoutEqualizerMap.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,x,y⟩
  exact map_add (Algebra.codRestrictEqLocusPushoutCocone R S) x y⟩

end GapPushoutEqualizerMap.Proofs
