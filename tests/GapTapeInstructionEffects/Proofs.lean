import GapTapeInstructionEffects.Article

namespace GapTapeInstructionEffects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,L,S,h,v,t⟩
  intro f d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,L,S,h,v,t⟩
  intro f
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,L,S,h,v,t⟩
  intro p x y
  rfl⟩

end GapTapeInstructionEffects.Proofs
