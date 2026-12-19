import GapPushoutCoconeCancellations.Article

namespace GapPushoutCoconeCancellations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact (PushoutCocone.isColimitOfEpiComp f g i s h).fac t WalkingSpan.left⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact (PushoutCocone.isColimitOfFactors (i ≫ f) (i ≫ g) i f g rfl rfl s h).fac t WalkingSpan.left⟩

end GapPushoutCoconeCancellations.Proofs
