import GapFlatKerTensors.Article

namespace GapFlatKerTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, P, Q, f, m, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, P, Q, f, ⟨hf⟩, x⟩
  exact (LinearMap.tensorKerEquiv R M f).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, M, P, Q, f, ⟨hf⟩⟩
  exact (LinearMap.tensorKerEquiv R M f).bijective⟩

end GapFlatKerTensors.Proofs
