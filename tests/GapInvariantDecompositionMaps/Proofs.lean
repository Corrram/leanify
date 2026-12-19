import GapInvariantDecompositionMaps.Article

namespace GapInvariantDecompositionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, J, N, ⟨p⟩, ⟨s⟩, ⟨h⟩, f⟩
  classical
  exact (p.ringEquiv s h).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, J, N, ⟨p⟩, ⟨s⟩, ⟨h⟩, f⟩
  classical
  exact (p.algEquiv ℕ s h).symm_apply_apply f⟩

end GapInvariantDecompositionMaps.Proofs
