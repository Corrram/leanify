import GapInternalForgetfulComparisons.Article

namespace GapInternalForgetfulComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G
  exact (monTypeEquivalenceMonForget.app G).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G
  exact (commMonTypeEquivalenceCommMonForget.app G).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro G
  exact (grpTypeEquivalenceGrpForget.app G).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro G
  exact (commGrpTypeEquivalenceCommGrpForgetGrp.app G).inv_hom_id⟩

end GapInternalForgetfulComparisons.Proofs
