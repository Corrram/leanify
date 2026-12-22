import GapFiberProductPointPairs.Article

namespace GapFiberProductPointPairs.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,f,g,x⟩
  exact Scheme.Pullback.SpecTensorTo_SpecOfPoint x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,f,g,T,q⟩
  exact (Scheme.Pullback.carrierEquiv (f := f) (g := g)).apply_symm_apply _⟩

end GapFiberProductPointPairs.Proofs
