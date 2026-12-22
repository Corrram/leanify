import GapVanishingOrderSequences.Article

namespace GapVanishingOrderSequences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, a, I⟩
  exact Ideal.exact_mulQuot_quotOfMul I⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, ⟨n⟩, ⟨d⟩, x, y⟩
  exact congrArg Multiplicative.toAdd (map_mul (Ring.ordMonoidHom (R := R)) x y)⟩

end GapVanishingOrderSequences.Proofs
