import GapSerreIdealContainment.Article

namespace GapSerreIdealContainment.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,B,d,A,x⟩
  exact LieSubmodule.subset_lieSpan x.property⟩

end GapSerreIdealContainment.Proofs
