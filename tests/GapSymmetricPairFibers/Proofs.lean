import GapSymmetricPairFibers.Article

namespace GapSymmetricPairFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨r,⟨h⟩,s,f,p⟩
  rfl⟩

end GapSymmetricPairFibers.Proofs
