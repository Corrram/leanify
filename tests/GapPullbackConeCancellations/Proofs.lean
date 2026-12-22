import GapPullbackConeCancellations.Article

namespace GapPullbackConeCancellations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact (PullbackCone.isLimitOfCompMono f g i s h).fac t WalkingCospan.left⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact (PullbackCone.isLimitOfFactors (f ≫ i) (g ≫ i) i f g rfl rfl s h).fac t WalkingCospan.left⟩

end GapPullbackConeCancellations.Proofs
