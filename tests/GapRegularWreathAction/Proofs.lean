import GapRegularWreathAction.Article

namespace GapRegularWreathAction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D _ G _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D _ G _ x
  rfl⟩

end GapRegularWreathAction.Proofs
