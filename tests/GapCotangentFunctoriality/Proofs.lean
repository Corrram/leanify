import GapCotangentFunctoriality.Article

namespace GapCotangentFunctoriality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P Q f _ x _
  exact congrArg (Sigma.mk x.1.2.1) (Algebra.Extension.CotangentSpace.map_cotangentComplex x.1.2.2 x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P Q f _ x _
  rfl⟩

end GapCotangentFunctoriality.Proofs
