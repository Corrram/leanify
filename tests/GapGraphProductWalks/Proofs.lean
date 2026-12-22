import GapGraphProductWalks.Article

namespace GapGraphProductWalks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, G, a, b, d, e, w, x⟩
  exact SimpleGraph.Walk.ofBoxProdLeft_boxProdLeft w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, G, a, b, d, e, w, x⟩
  exact SimpleGraph.Walk.ofBoxProdRight_boxProdRight w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, G, H, x, y⟩
  rfl⟩

end GapGraphProductWalks.Proofs
