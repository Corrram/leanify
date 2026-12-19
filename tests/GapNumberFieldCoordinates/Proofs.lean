import GapNumberFieldCoordinates.Article

namespace GapNumberFieldCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, ⟨n⟩, a⟩
  exact congrArg (fun v => (⟨K, f, ⟨n⟩, v⟩ : NumberFieldEmbeddingCoordinates)) (NumberField.canonicalEmbedding_eq_basisMatrix_mulVec (a : K))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, f, ⟨n⟩, a⟩
  exact ⟨(a : K), ⟨a, rfl⟩, rfl⟩⟩

end GapNumberFieldCoordinates.Proofs
