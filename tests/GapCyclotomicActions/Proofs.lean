import GapCyclotomicActions.Article

namespace GapCyclotomicActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, ⟨d⟩, n, ⟨z⟩, g, t, h⟩
  exact congrArg (fun y => (⟨L, y⟩ : RootActionResult)) (modularCyclotomicCharacter'.spec' L n g h)⟩

end GapCyclotomicActions.Proofs
