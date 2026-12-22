import GapDifferentialLifts.Article

namespace GapDifferentialLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, s, D, a, b⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, s, a⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, S, s⟩
  exact (KaehlerDifferential.endEquivAuxEquiv R S).bijective⟩

end GapDifferentialLifts.Proofs
