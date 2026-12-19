import GapProjectiveChartIntersections.Article

namespace GapProjectiveChartIntersections.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact Proj.awayι_toSpecZero A f h (Nat.succ_pos n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,n,m,⟨f,h⟩,y,k⟩
  let := g
  exact Iso.hom_inv_id _⟩

end GapProjectiveChartIntersections.Proofs
