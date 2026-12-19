import GapInternalHomCurrying.Article

namespace GapInternalHomCurrying.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,h,X,Y,Z,x⟩
  exact (((MonoidalClosed.internalHomAdjunction₂ (C := C)).adj X).homEquiv Y Z).symm_apply_apply x⟩

end GapInternalHomCurrying.Proofs
