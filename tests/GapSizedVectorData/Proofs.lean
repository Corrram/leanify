import GapSizedVectorData.Article

namespace GapSizedVectorData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X v w rfl
  exact congrArg (Sigma.mk v.1) List.Vector.reverse_reverse⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X v w rfl
  rfl⟩

end GapSizedVectorData.Proofs
