import GapUniversalElementRepresentations.Article

namespace GapUniversalElementRepresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,E,X,h,x⟩
  exact ((CategoryTheory.Functor.Elements.corepresentableByOfIsInitial h).homEquiv).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,E,X,h,x⟩
  exact ((CategoryTheory.Functor.Elements.representableByOfIsInitial h).homEquiv).apply_symm_apply x⟩

end GapUniversalElementRepresentations.Proofs
