import GapTotalComplexDegrees.Article

namespace GapTotalComplexDegrees.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, c, t, i, j⟩
  exact ⟨rfl, rfl, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, c, t, ⟨h⟩, i, j, k⟩
  exact h.assoc i j k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I, m, c, t, i, j⟩
  exact map_mul (ComplexShape.TensorSigns.ε' c) (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)⟩

end GapTotalComplexDegrees.Proofs
