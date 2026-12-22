import GapLaxBraidedReconstructions.Article

namespace GapLaxBraidedReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,h,F⟩
  exact (LaxBraidedFunctor.isoOfComponents (F := F) (G := F) (fun X => Iso.refl (F.obj X))).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,h,F,G,f⟩
  exact ((LaxBraidedFunctor.fullyFaithfulForget (C := C) (D := C)).preimageIso (LaxBraidedFunctor.forget.mapIso f)).hom_inv_id⟩

end GapLaxBraidedReconstructions.Proofs
