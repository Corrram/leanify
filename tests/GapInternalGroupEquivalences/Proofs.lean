import GapInternalGroupEquivalences.Article

namespace GapInternalGroupEquivalences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G
  exact (grpTypeEquivalenceGrp.counitIso.app G).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G
  exact (commGrpTypeEquivalenceCommGrp.counitIso.app G).inv_hom_id⟩

end GapInternalGroupEquivalences.Proofs
