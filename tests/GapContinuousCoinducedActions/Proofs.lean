import GapContinuousCoinducedActions.Article

namespace GapContinuousCoinducedActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,z,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,V,v,m,ρ,x,z⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,u,z⟩
  rfl⟩

end GapContinuousCoinducedActions.Proofs
