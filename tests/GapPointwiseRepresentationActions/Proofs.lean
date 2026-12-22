import GapPointwiseRepresentationActions.Article

namespace GapPointwiseRepresentationActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, X, g⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, V, X, g⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, V, W, f, x⟩
  rfl⟩

end GapPointwiseRepresentationActions.Proofs
