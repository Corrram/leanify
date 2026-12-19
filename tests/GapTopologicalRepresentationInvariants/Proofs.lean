import GapTopologicalRepresentationInvariants.Article

namespace GapTopologicalRepresentationInvariants.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,A,f,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,A,φ,f,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,A,φ,f,x⟩
  rfl⟩

end GapTopologicalRepresentationInvariants.Proofs
