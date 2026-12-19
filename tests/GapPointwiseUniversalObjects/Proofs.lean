import GapPointwiseUniversalObjects.Article

namespace GapPointwiseUniversalObjects.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,h⟩
  exact (CategoryTheory.Functor.isInitial (F := F) h).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,h⟩
  exact (CategoryTheory.Functor.isTerminal (F := F) h).hom_ext _ _⟩

end GapPointwiseUniversalObjects.Proofs
