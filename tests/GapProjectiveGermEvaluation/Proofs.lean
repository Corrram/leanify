import GapProjectiveGermEvaluation.Article

namespace GapProjectiveGermEvaluation.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,U,x⟩
  let := g
  exact germ_comp_stalkToFiberRingHom A U x.val x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,U,s⟩
  let := g
  exact s.property⟩

end GapProjectiveGermEvaluation.Proofs
