import GapIntegralPresentations.Article

namespace GapIntegralPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, B, a, b, c, ⟨t⟩, ⟨h⟩, x⟩
  exact (IsIntegralClosure.equiv R A B (integralClosure R B)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, B, a, b, c, ⟨t⟩, ⟨h⟩, x⟩
  exact IsIntegralClosure.algebraMap_lift R A B x⟩

end GapIntegralPresentations.Proofs
