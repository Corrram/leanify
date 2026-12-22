import GapFreeTensorEvaluations.Article

namespace GapFreeTensorEvaluations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.FreeMonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,I,X,Y,g,f⟩
  change (project g).map (homMk f) ≫ (project g).map (Groupoid.inv (homMk f)) = 𝟙 ((project g).obj X)
  rw [← Functor.map_comp, Groupoid.comp_inv, CategoryTheory.Functor.map_id]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,I,X,Y,g,f⟩
  change (project g).map f ≫ (project g).map (Groupoid.inv f) = 𝟙 ((project g).obj X)
  rw [← Functor.map_comp, Groupoid.comp_inv, CategoryTheory.Functor.map_id]⟩

end GapFreeTensorEvaluations.Proofs
