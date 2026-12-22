import GapBimonoidObjectReconstructions.Article

namespace GapBimonoidObjectReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,h,X⟩
  exact ((Bimon.equivMonComon (C := C)).unitIso.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,h,X,r⟩
  rfl⟩

end GapBimonoidObjectReconstructions.Proofs
