import GapRamificationFields.Article

namespace GapRamificationFields.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, z⟩
  exact congrArg (fun y => (⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, y⟩ : DecompositionSourcePoint)) ((IsDecompositionField.ringEquiv K L P D E).symm_apply_apply z)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, z⟩
  exact congrArg (fun y => (⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, y⟩ : InertiaSourcePoint)) ((IsInertiaField.ringEquiv K L P D E).symm_apply_apply z)⟩

end GapRamificationFields.Proofs
