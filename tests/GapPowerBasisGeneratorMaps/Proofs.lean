import GapPowerBasisGeneratorMaps.Article

namespace GapPowerBasisGeneratorMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P⟩
  exact P.aeval_minpolyGen⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,P,e⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,T,t,b,P,x,⟨h⟩⟩
  exact P.lift_gen x h⟩

end GapPowerBasisGeneratorMaps.Proofs
