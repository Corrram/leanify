import GapFieldValuedPoints.Article

namespace GapFieldValuedPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,X,f⟩
  let := k
  exact (Scheme.SpecToEquivOfField K X).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,X,x,f,h⟩
  let := k
  have := h.down
  exact Scheme.residue_descResidueField f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,x⟩
  exact Iso.hom_inv_id _⟩

end GapFieldValuedPoints.Proofs
