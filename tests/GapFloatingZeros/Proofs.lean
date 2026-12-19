import GapFloatingZeros.Article

namespace GapFloatingZeros.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨c,s⟩
  let _ := c
  refine ⟨rfl, rfl, ?_⟩
  simp [FP.toRat, FP.Float.zero, Int.shift2, Rat.mkRat_eq_div]
  cases FP.emin <;> simp⟩

end GapFloatingZeros.Proofs
