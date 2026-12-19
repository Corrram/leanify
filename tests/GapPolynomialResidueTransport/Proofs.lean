import GapPolynomialResidueTransport.Article

namespace GapPolynomialResidueTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,P,Q,⟨h⟩,b,⟨t⟩,w,x⟩
  exact (Polynomial.residueFieldMapCAlgEquiv P.asIdeal Q.asIdeal w.down).symm_apply_apply x⟩

end GapPolynomialResidueTransport.Proofs
