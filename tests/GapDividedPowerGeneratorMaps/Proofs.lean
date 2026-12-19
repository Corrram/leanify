import GapDividedPowerGeneratorMaps.Article

namespace GapDividedPowerGeneratorMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,d,f,U,h,g,b⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,d,f,h,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,d,J,e,f,h⟩
  rfl⟩

end GapDividedPowerGeneratorMaps.Proofs
