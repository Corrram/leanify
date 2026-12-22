import GapCoreMonoidalComparisons.Article

namespace GapCoreMonoidalComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,F,h,X,Y⟩
  exact ((CategoryTheory.Functor.CoreMonoidal.ofLaxMonoidal F).μIso X Y).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,F,h,X,Y⟩
  exact ((CategoryTheory.Functor.CoreMonoidal.ofOplaxMonoidal F).μIso X Y).inv_hom_id⟩

end GapCoreMonoidalComparisons.Proofs
