import GapExtremalPointRecursion.Article

namespace GapExtremalPointRecursion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x⟩
  intro h
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,x⟩
  intro h
  rfl⟩

end GapExtremalPointRecursion.Proofs
