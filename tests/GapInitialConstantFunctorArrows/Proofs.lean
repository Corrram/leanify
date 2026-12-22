import GapInitialConstantFunctorArrows.Article

namespace GapInitialConstantFunctorArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,u,F,x⟩
  exact (Functor.isInitialConst C u).hom_ext _ _⟩

end GapInitialConstantFunctorArrows.Proofs
