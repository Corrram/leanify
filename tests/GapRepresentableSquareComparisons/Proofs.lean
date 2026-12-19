import GapRepresentableSquareComparisons.Article

namespace GapRepresentableSquareComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,a,x⟩
  exact (a.isLimitCoyonedaEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,a,x⟩
  exact (PushoutCocone.isColimitYonedaEquiv a).symm_apply_apply x⟩

end GapRepresentableSquareComparisons.Proofs
