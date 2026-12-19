import GapResidueScalarTransport.Article

namespace GapResidueScalarTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,Q,⟨h⟩,b,⟨t⟩,f,w,x⟩
  exact (Ideal.residueFieldAlgEquiv' P.asIdeal Q.asIdeal Q.asIdeal f w.down).symm_apply_apply x⟩

end GapResidueScalarTransport.Proofs
