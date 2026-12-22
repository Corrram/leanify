import GapSubrepresentationConversions.Article

namespace GapSubrepresentationConversions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,M,m,u,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,G,g,ρ,W,z,x⟩
  rfl⟩

end GapSubrepresentationConversions.Proofs
