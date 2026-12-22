import GapBifunctorTensorComparisons.Article

namespace GapBifunctorTensorComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal.ofBifunctor

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,F,e,t,⟨a⟩,⟨l⟩,⟨r⟩,X,Y⟩
  exact ((CategoryTheory.Functor.CoreMonoidal.ofBifunctor e t a l r).μIso X Y).hom_inv_id⟩

end GapBifunctorTensorComparisons.Proofs
