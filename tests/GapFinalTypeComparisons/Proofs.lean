import GapFinalTypeComparisons.Article

namespace GapFinalTypeComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,P,⟨h⟩,x,y⟩
  intro hxy
  exact (CategoryTheory.Functor.bijective_sectionsPrecomp F P).injective hxy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,P,⟨h⟩,x,y⟩
  intro hxy
  exact (CategoryTheory.Functor.bijective_colimitTypePrecomp F P).injective hxy⟩

end GapFinalTypeComparisons.Proofs
