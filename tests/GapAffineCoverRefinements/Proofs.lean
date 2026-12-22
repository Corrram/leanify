import GapAffineCoverRefinements.Article

namespace GapAffineCoverRefinements.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,i⟩
  exact U.fromAffineRefinement.w₀ i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,U,f,i⟩
  exact U.pullbackCoverAffineRefinementObjIso_inv_map f i⟩

end GapAffineCoverRefinements.Proofs
