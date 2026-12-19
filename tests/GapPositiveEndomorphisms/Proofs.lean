import GapPositiveEndomorphisms.Article

namespace GapPositiveEndomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ _ _ f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ _ _ f
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M _ _ _ _ f
  rfl⟩

end GapPositiveEndomorphisms.Proofs
