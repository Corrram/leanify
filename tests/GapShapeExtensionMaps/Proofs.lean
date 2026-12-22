import GapShapeExtensionMaps.Article

namespace GapShapeExtensionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, J, d, e, ⟨h⟩, X, Y⟩
  intro f p j
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, J, d, e, ⟨h⟩, X, Y⟩
  intro f i
  rfl⟩

end GapShapeExtensionMaps.Proofs
