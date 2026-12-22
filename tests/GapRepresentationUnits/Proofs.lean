import GapRepresentationUnits.Article

namespace GapRepresentationUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,z,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,M,m,a,z,x⟩
  rfl⟩

end GapRepresentationUnits.Proofs
