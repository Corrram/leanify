import GapDyadicNumberData.Article

namespace GapDyadicNumberData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x y h
  exact Dyadic.toRealOrderEmbedding.injective h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x y z a rfl b rfl rfl
  exact Dyadic.toReal_add _ _⟩

end GapDyadicNumberData.Proofs
