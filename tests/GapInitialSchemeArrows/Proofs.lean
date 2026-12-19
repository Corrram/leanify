import GapInitialSchemeArrows.Article

namespace GapInitialSchemeArrows.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact Scheme.eq_emptyTo _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,h,f⟩
  have := h.down
  exact (isInitialOfIsEmpty (X := X)).hom_ext _ _⟩

end GapInitialSchemeArrows.Proofs
