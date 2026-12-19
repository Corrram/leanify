import GapInfinitePlaceProducts.Article

namespace GapInfinitePlaceProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.AdeleRing.ofCompletion (NumberField.RingOfIntegers R) R v) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.IdeleGroup.ofCompletion (NumberField.RingOfIntegers R) R v) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.IdeleClassGroup.ofCompletion (NumberField.RingOfIntegers R) R v) x y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.InfiniteAdeleRing.ofCompletion v) x y⟩

end GapInfinitePlaceProducts.Proofs
