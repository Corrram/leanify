import GapGroupAutomorphismsWithZero.Article

namespace GapGroupAutomorphismsWithZero.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d
  unfold MulEquiv.unzero
  rw [MulEquiv.withZero.apply_symm_apply]⟩

end GapGroupAutomorphismsWithZero.Proofs
