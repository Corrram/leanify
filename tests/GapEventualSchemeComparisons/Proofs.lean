import GapEventualSchemeComparisons.Article

namespace GapEventualSchemeComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  let := k
  have := q.down
  have := c.down
  have : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down
  exact A.range_g_subset⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  let := k
  have := q.down
  have := c.down
  have : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down
  simp [ExistsHomHomCompEqCompAux.g]
  rw [pullback.lift_fst]⟩

end GapEventualSchemeComparisons.Proofs
