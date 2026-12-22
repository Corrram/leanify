import GapWeakLimitLegs.Article

namespace GapWeakLimitLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a,h,d,k⟩
  exact (h.isWeakLimit).fac d k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,a,d,k⟩
  exact ((WeakLimitCone.ofLimitCone a).isWeakLimit).fac d k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,j,F,⟨h⟩,d,k⟩
  exact (weakLimit.isWeakLimit F).fac d k⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,J,j,F,a,L,R,e,h,d,k⟩
  exact (IsWeakLimit.ofRightAdjoint e h).fac d k⟩

end GapWeakLimitLegs.Proofs
