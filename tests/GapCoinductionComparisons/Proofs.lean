import GapCoinductionComparisons.Article

namespace GapCoinductionComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,H,h,φ,A,x⟩
  exact (Rep.coindVEquiv φ A).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,H,h,φ,A,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.coindIso φ A) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,H,h,φ,A,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply ((Rep.coindFunctorIso (k := R) φ).app A) x⟩

end GapCoinductionComparisons.Proofs
