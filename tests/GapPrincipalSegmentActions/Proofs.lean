import GapPrincipalSegmentActions.Article

namespace GapPrincipalSegmentActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,B,s,f⟩
  intro x
  exact ⟨f.subrelIso_apply x,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,B,s,f⟩
  intro S h k x
  rfl⟩

end GapPrincipalSegmentActions.Proofs
