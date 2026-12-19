import GapDependentPairRecursion.Article

namespace GapDependentPairRecursion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f,h⟩
  intro a b
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f,h⟩
  intro a b
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,⟨h⟩,f⟩
  intro a b
  rfl⟩

end GapDependentPairRecursion.Proofs
