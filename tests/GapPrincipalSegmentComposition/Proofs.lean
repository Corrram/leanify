import GapPrincipalSegmentComposition.Article

namespace GapPrincipalSegmentComposition.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,B,s,f⟩
  intro C t h g u x
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,B,s,f⟩
  intro u v x
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,r,B,s,f⟩
  intro w C t h g x
  exact f.transPrincipal_apply g x⟩

end GapPrincipalSegmentComposition.Proofs
