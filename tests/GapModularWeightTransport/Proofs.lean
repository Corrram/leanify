import GapModularWeightTransport.Article

namespace GapModularWeightTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,l,⟨h⟩,f,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,l,⟨h⟩,f,z⟩
  rfl⟩

end GapModularWeightTransport.Proofs
