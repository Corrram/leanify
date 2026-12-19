import GapSubobjectFunctorActions.Article

namespace GapSubobjectFunctorActions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,F,a⟩
  exact CategoryTheory.Functor.map_id _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,F,G,A,B,h,x⟩
  exact ((Subobject.lowerAdjunction h).homEquiv A B).symm_apply_apply x⟩

end GapSubobjectFunctorActions.Proofs
