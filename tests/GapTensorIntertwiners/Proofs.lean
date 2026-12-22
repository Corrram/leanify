import GapTensorIntertwiners.Article

namespace GapTensorIntertwiners.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, U, V, W, f⟩
  intro u v; rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, U, V, W, f⟩
  intro u v; rfl⟩

end GapTensorIntertwiners.Proofs
