import GapAmbientComponentData.Article

namespace GapAmbientComponentData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X C A B x hA hB hx
  obtain ⟨hn,h⟩ := (hA x).mp hx
  apply (hB x).mpr
  change C.1.connectedComponentMk x = RestoreVertices C.1 C.2.1 C.2.2
  rw [← h]
  rfl⟩

end GapAmbientComponentData.Proofs
