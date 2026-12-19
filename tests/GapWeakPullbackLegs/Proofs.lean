import GapWeakPullbackLegs.Article

namespace GapWeakPullbackLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,⟨h⟩,d⟩
  exact (weakPullback.isWeakLimit f g).fac d WalkingCospan.left⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,⟨h⟩,d⟩
  exact (weakPullbackIsWeakPullback f g).fac d WalkingCospan.left⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact (PullbackCone.mkSelfIsWeakLimit h).fac d WalkingCospan.left⟩

end GapWeakPullbackLegs.Proofs
