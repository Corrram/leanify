import GapBinaryData.Article

namespace GapBinaryData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x y z rfl h
  exact Num.pos.inj h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x y z rfl h
  exact ZNum.neg.inj h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro x y z rfl h
  exact SNum.nz.inj h⟩

end GapBinaryData.Proofs
