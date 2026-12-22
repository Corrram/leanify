import GapConeDiagramMaps.Article

namespace GapConeDiagramMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

end GapConeDiagramMaps.Proofs
