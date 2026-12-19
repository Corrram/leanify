import GapContinuousIntertwinerIdentities.Article

namespace GapContinuousIntertwinerIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,V,v,m,ρ,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,V,v,m,ρ,f,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,V,v,m,ρ,H,f,x⟩
  rfl⟩

end GapContinuousIntertwinerIdentities.Proofs
