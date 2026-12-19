import GapHeterogeneousTensor.Article

namespace GapHeterogeneousTensor.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, A, B, h, k, f, g, ⟨e⟩, x, y⟩
  exact Algebra.TensorProduct.mapRingHom_tmul f g g e e x y⟩

end GapHeterogeneousTensor.Proofs
