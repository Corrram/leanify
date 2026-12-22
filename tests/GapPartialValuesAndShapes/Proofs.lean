import GapPartialValuesAndShapes.Article

namespace GapPartialValuesAndShapes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,P,f⟩
  intro h
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B⟩
  intro X
  rfl⟩

end GapPartialValuesAndShapes.Proofs
