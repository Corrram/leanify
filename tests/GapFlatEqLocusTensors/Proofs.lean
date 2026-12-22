import GapFlatEqLocusTensors.Article

namespace GapFlatEqLocusTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, P, Q, f, g, m, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, P, Q, f, g, ⟨hf⟩, x⟩
  exact (LinearMap.tensorEqLocusEquiv R M f g).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, M, P, Q, f, g, ⟨hf⟩⟩
  exact (LinearMap.tensorEqLocusEquiv R M f g).bijective⟩

end GapFlatEqLocusTensors.Proofs
