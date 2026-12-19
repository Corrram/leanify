import GapIntegralTransports.Article

namespace GapIntegralTransports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, f, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, f, x⟩
  exact (AlgEquiv.mapIntegralClosure f).symm_apply_apply x⟩

end GapIntegralTransports.Proofs
