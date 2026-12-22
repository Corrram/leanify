import GapLogarithmicUnitSums.Article

namespace GapLogarithmicUnitSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x,y⟩
  exact map_add (NumberField.Units.logEmbedding R) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x,y⟩
  exact map_add (NumberField.Units.logEmbeddingQuot R) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,f,x,y⟩
  exact map_mul (NumberField.Units.complexEmbedding f) x y⟩

end GapLogarithmicUnitSums.Proofs
