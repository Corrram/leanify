import GapRelativeOrderCarriers.Article

namespace GapRelativeOrderCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,P,s,p⟩
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,P,s,p⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,h,s,p⟩
  intro x
  rfl⟩

end GapRelativeOrderCarriers.Proofs
