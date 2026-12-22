import GapPowerBasisGeneratorEquivalences.Article

namespace GapPowerBasisGeneratorEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,P,Q,⟨h⟩,⟨k⟩⟩
  exact PowerBasis.equivOfRoot_gen P Q h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,P,Q,⟨h⟩⟩
  exact PowerBasis.equivOfMinpoly_gen P Q h⟩

end GapPowerBasisGeneratorEquivalences.Proofs
