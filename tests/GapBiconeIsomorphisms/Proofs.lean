import GapBiconeIsomorphisms.Article

namespace GapBiconeIsomorphisms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,I,F,a,d,e,h,k⟩
  exact (Bicones.ext e h k).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,I,⟨h⟩⟩
  exact (HasBiproductsOfShape.colimIsoLim (J := I) (C := C)).hom_inv_id⟩

end GapBiconeIsomorphisms.Proofs
