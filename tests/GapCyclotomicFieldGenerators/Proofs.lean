import GapCyclotomicFieldGenerators.Article

namespace GapCyclotomicFieldGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,m,⟨u⟩,z,⟨c⟩,⟨h⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,m,⟨u⟩,z,⟨c⟩,⟨h⟩⟩
  rfl⟩

end GapCyclotomicFieldGenerators.Proofs
