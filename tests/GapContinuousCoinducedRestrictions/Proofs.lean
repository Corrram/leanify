import GapContinuousCoinducedRestrictions.Article

namespace GapContinuousCoinducedRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,u,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,h,u,z⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,V,v,m,ρ,f,h,x⟩
  rfl⟩

end GapContinuousCoinducedRestrictions.Proofs
