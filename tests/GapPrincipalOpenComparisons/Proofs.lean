import GapPrincipalOpenComparisons.Article

namespace GapPrincipalOpenComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f,r⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,U,h,k,r⟩
  exact Iso.hom_inv_id _⟩

end GapPrincipalOpenComparisons.Proofs
