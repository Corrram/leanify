import GapWeakPullbackConstructions.Article

namespace GapWeakPullbackConstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact (PullbackCone.isWeakLimitAux a h.lift (fun u => h.fac u WalkingCospan.left) (fun u => h.fac u WalkingCospan.right)).fac d WalkingCospan.right⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact (PullbackCone.isWeakLimitAux' a (fun u => PullbackCone.IsWeakLimit.lift' h u.fst u.snd u.condition)).fac d WalkingCospan.right⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact (PullbackCone.IsWeakLimit.mk a.condition h.lift (fun u => h.fac u WalkingCospan.left) (fun u => h.fac u WalkingCospan.right)).fac d WalkingCospan.right⟩

end GapWeakPullbackConstructions.Proofs
