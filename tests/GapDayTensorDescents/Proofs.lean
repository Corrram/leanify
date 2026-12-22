import GapDayTensorDescents.Article

namespace GapDayTensorDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory ExternalProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G⟩
  exact (DayFunctor.isoPointwiseLeftKanExtension F G).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G,H,t⟩
  exact DayFunctor.η_comp_tensorDec (F := F) (G := G) (H := H) t⟩

end GapDayTensorDescents.Proofs
