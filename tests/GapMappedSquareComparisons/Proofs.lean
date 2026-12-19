import GapMappedSquareComparisons.Article

namespace GapMappedSquareComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,a,G,x⟩
  exact (PullbackCone.isLimitMapConeEquiv a G).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,a,G,x⟩
  exact (PushoutCocone.isColimitMapCoconeEquiv a G).apply_symm_apply x⟩

end GapMappedSquareComparisons.Proofs
