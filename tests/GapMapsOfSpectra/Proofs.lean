import GapMapsOfSpectra.Article

namespace GapMapsOfSpectra.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f⟩
  exact Spec.homEquiv.symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,f⟩
  exact Spec.homEquivRingHom.apply_symm_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,B,a,b,f⟩
  let := a
  let := b
  exact Spec.homEquivAlgHom.apply_symm_apply f⟩

end GapMapsOfSpectra.Proofs
