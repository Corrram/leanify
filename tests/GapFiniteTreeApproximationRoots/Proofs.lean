import GapFiniteTreeApproximationRoots.Article

namespace GapFiniteTreeApproximationRoots.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,a⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F,x,h⟩
  intro n
  rfl⟩

end GapFiniteTreeApproximationRoots.Proofs
