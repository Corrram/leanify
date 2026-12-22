import GapFlatEqualizerRings.Article

namespace GapFlatEqualizerRings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, f, g, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, f, g, ⟨hf⟩⟩
  exact (AlgHom.tensorEqualizerEquiv R A f g).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, S, T, A, s, t, a, b, ⟨k⟩, ⟨hf⟩, ⟨hs⟩⟩
  exact (Algebra.kerTensorProductMapIdToAlgHomEquiv R S T A hs).bijective⟩

end GapFlatEqualizerRings.Proofs
