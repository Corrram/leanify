import GapDivisorialOrderTests.Article

namespace GapDivisorialOrderTests.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,h,k,⟨z,p⟩,f,g⟩
  have := h.down
  have := k.down
  exact map_mul (Scheme.ordHom z p) f g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,h,U,V⟩
  have := h.down
  exact (f.opensFunctorAdjunction.homEquiv U V).bijective⟩

end GapDivisorialOrderTests.Proofs
