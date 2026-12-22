import GapDifferentialBaseChange.Article

namespace GapDifferentialBaseChange.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, B, a, b, c, ⟨k⟩, x⟩
  exact KaehlerDifferential.map_D R R A B x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, B, a, b, c, ⟨k⟩, x, y⟩
  exact KaehlerDifferential.mapBaseChange_tmul R A B x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, B, a, b, c, ⟨k⟩, x⟩
  rfl⟩

end GapDifferentialBaseChange.Proofs
