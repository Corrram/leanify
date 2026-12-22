import GapLimitComparisonCharts.Article

namespace GapLimitComparisonCharts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  let := k
  have := q.down
  have := c.down
  have : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down
  exact A.𝒰D₀.covers⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  let := k
  have := q.down
  have := c.down
  have : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down
  exact fun j => (A.hc' j).lift_self⟩

end GapLimitComparisonCharts.Proofs
