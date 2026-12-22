import GapOrderSequences.Article

namespace GapOrderSequences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, a, I⟩
  exact Ideal.exact_mulQuot_quotOfMul I⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, a, I⟩
  exact Ideal.mulQuot_injective I a.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, ⟨h⟩, ⟨k⟩, x, y⟩
  exact map_mul Ring.ordMonoidHom x y⟩

end GapOrderSequences.Proofs
