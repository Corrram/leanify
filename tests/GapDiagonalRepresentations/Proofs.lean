import GapDiagonalRepresentations.Article

namespace GapDiagonalRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,n,x⟩
  exact (Rep.diagonalHomEquiv R G n A).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,n,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (Rep.diagonalSuccIsoTensorTrivial R G n) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,n,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (Rep.diagonalSuccIsoFree R G n) x⟩

end GapDiagonalRepresentations.Proofs
