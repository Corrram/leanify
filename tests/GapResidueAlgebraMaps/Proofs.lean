import GapResidueAlgebraMaps.Article

namespace GapResidueAlgebraMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,⟨u⟩,⟨v⟩,⟨l⟩,f,⟨h⟩,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,⟨u⟩,⟨v⟩,⟨l⟩,f,x⟩
  rfl⟩

end GapResidueAlgebraMaps.Proofs
