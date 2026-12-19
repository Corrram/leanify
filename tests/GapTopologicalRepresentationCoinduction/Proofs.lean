import GapTopologicalRepresentationCoinduction.Article

namespace GapTopologicalRepresentationCoinduction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,A,x,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,A,f,u,z⟩
  rfl⟩

end GapTopologicalRepresentationCoinduction.Proofs
