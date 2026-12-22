import GapTruncatedData.Article

namespace GapTruncatedData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x y
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X s A h
  exact congrArg Set.up (Set.ext h)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x a rfl
  rfl⟩

end GapTruncatedData.Proofs
