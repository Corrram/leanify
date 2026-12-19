import GapSimpleAlgebraMaps.Article

namespace GapSimpleAlgebraMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, a, r, c, ⟨t⟩, b, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨F, f, S, T, a, b, x, y, ⟨hx⟩, ⟨h⟩, z⟩
  exact (Algebra.adjoin.liftSingleton F x y h).commutes z⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, C, a, b, c, ⟨t⟩, D, d, f⟩
  exact (algHomEquivSigma (B := B)).symm_apply_apply f⟩

end GapSimpleAlgebraMaps.Proofs
