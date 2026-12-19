import GapDiophantinePolynomialValues.Article

namespace GapDiophantinePolynomialValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,z,x⟩
  exact Poly.const_apply z x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,f,x⟩
  exact Poly.sumsq_nonneg x f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,f,p,x⟩
  exact Poly.map_apply f p x⟩

end GapDiophantinePolynomialValues.Proofs
