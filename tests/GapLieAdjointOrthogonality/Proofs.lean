import GapLieAdjointOrthogonality.Article

namespace GapLieAdjointOrthogonality.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,x,y⟩
  exact (LieDerivation.IsKilling.rangeAdOrthogonal R L).add_mem x.property y.property⟩

end GapLieAdjointOrthogonality.Proofs
