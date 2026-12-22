import GapQuotientUnits.Article

namespace GapQuotientUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro M _ C u _ rfl
  exact C.refl 1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro M _ C u _ rfl
  exact C.refl 0⟩

end GapQuotientUnits.Proofs
