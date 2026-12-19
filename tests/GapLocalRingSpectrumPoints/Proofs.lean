import GapLocalRingSpectrumPoints.Article

namespace GapLocalRingSpectrumPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,h,X,f⟩
  have := h.down
  exact (SpecToEquivOfLocalRing X R).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,h,X,f⟩
  rfl⟩

end GapLocalRingSpectrumPoints.Proofs
