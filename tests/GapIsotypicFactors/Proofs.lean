import GapIsotypicFactors.Article

namespace GapIsotypicFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, N⟩
  exact Submodule.le_isotypicComponent _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, ⟨s⟩, f⟩
  classical
  exact (IsSemisimpleModule.endRingEquiv R M).symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, M, ⟨s⟩, f⟩
  classical
  exact (IsSemisimpleModule.endAlgEquiv ℕ R M).symm_apply_apply f⟩

end GapIsotypicFactors.Proofs
