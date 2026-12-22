import GapContinuousCoinductionModels.Article

namespace GapContinuousCoinductionModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,V,v,m,x⟩
  exact ((ContRepresentation.coind₁Equivcoind (R := ℝ) (G := G) (V := V)).toContinuousLinearEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,u,x,y⟩
  exact u.property x y⟩

end GapContinuousCoinductionModels.Proofs
