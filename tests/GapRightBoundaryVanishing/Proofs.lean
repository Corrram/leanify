import GapRightBoundaryVanishing.Article

namespace GapRightBoundaryVanishing.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,h⟩
  exact h.ι_g'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,h⟩
  exact h.liftH_ι _ _⟩

end GapRightBoundaryVanishing.Proofs
