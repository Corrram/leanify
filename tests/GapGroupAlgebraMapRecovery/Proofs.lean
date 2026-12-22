import GapGroupAlgebraMapRecovery.Article

namespace GapGroupAlgebraMapRecovery.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,d,G,H,g,h,f⟩
  let := g
  let := h
  have := d.down
  exact (MonoidAlgebra.mapDomainBialgHomEquiv (R := R) (G := G) (H := H)).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,d,G,H,g,h,f⟩
  let := g
  let := h
  have := d.down
  exact (MonoidAlgebra.mapDomainBialgHomMulEquiv (R := R) (G := G) (H := H)).symm_apply_apply f⟩

end GapGroupAlgebraMapRecovery.Proofs
