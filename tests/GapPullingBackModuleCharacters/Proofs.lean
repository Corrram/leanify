import GapPullingBackModuleCharacters.Article

namespace GapPullingBackModuleCharacters.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ x
  rfl⟩

end GapPullingBackModuleCharacters.Proofs
