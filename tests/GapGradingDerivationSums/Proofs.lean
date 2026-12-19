import GapGradingDerivationSums.Article

namespace GapGradingDerivationSums.Proofs
open Leanify.Types
open LieAlgebra DirectSum

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,I,m,d,V,v,φ,x,y⟩
  exact map_add (LieDerivation.ofGrading V φ) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,L,l,a,I,m,d,V,v,φ,x,y⟩
  exact map_add (LieDerivation.ofGradingSum V φ) x y⟩

end GapGradingDerivationSums.Proofs
