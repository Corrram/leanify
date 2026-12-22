import GapStackInstructionEffects.Article

namespace GapStackInstructionEffects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,L,S,h,A,v,t⟩
  intro k f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,L,S,h,A,v,t⟩
  intro k f
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,L,S,h,A,v,t⟩
  intro k f
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K,L,S,h,A,v,t⟩
  intro f g
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨K,L,S,h,A,v,t⟩
  intro p x y
  rfl⟩

end GapStackInstructionEffects.Proofs
