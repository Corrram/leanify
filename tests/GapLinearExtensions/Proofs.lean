import GapLinearExtensions.Article

namespace GapLinearExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, M, f, a, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, M, f⟩
  exact (LinearMap.liftBaseChangeEquiv A).symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, M, f⟩
  rfl⟩

end GapLinearExtensions.Proofs
