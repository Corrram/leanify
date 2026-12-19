import GapProjectiveStalkComparisons.Article

namespace GapProjectiveStalkComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,U,x,s⟩
  let := g
  exact Proj.stalkIso'_germ A U x.val x.property s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,x,s⟩
  let := g
  exact (Proj.stalkIso' A x).symm_apply_apply s⟩

end GapProjectiveStalkComparisons.Proofs
