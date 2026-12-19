import GapRootAlgebraCoefficients.Article

namespace GapRootAlgebraCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,x⟩
  exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X⟩

end GapRootAlgebraCoefficients.Proofs
