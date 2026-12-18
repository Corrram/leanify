import GapAutomatonTransitionsData.Article

namespace GapAutomatonTransitionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X S M
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X S M
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X S M s x N rfl
  rfl⟩

end GapAutomatonTransitionsData.Proofs
