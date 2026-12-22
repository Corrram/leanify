import GapPowerBasisHomomorphisms.Article

namespace GapPowerBasisHomomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,p,x⟩
  exact (PowerBasis.liftEquiv (S' := T) p).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,⟨h⟩,p,x⟩
  exact (PowerBasis.liftEquiv' (B := T) p).symm_apply_apply x⟩

end GapPowerBasisHomomorphisms.Proofs
