import GapMixedBasisMatrix.Article

namespace GapMixedBasisMatrix.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,f,⟨h⟩,i⟩
  exact NumberField.mixedEmbedding.stdBasis_repr_eq_matrixToStdBasis_mul R f h i⟩

end GapMixedBasisMatrix.Proofs
