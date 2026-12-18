import GapBasisRefinementData.Article

namespace GapBasisRefinementData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨I,F,y⟩ A h x hx
  subst x
  exact (h _).mpr (F.top_mem y)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X ⟨I,F,i,j,y,hy⟩ A h x hx
  subst x
  exact (h _).mpr (F.inter_mem i j y hy)⟩

end GapBasisRefinementData.Proofs
