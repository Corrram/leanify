import GapFinitePlaceProducts.Article

namespace GapFinitePlaceProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.AdeleRing.ofAdicCompletion (NumberField.RingOfIntegers R) R v) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.IdeleGroup.ofAdicCompletion (NumberField.RingOfIntegers R) R v) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_mul (NumberField.IdeleClassGroup.ofAdicCompletion (NumberField.RingOfIntegers R) R v) x y⟩

end GapFinitePlaceProducts.Proofs
