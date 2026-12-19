import GapWhiskeredBicones.Article

namespace GapWhiskeredBicones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,I,F,J,a,g⟩
  exact (Bicone.whiskerToCone a g).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,I,F,J,a,g⟩
  exact (Bicone.whiskerToCocone a g).inv_hom_id⟩

end GapWhiskeredBicones.Proofs
