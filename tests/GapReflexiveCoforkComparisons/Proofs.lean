import GapReflexiveCoforkComparisons.Article

namespace GapReflexiveCoforkComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,a⟩
  exact (reflexiveCoforkEquivCoforkObjIso F a).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,a,x⟩
  exact (ReflexiveCofork.isColimitEquiv F a).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,F,a⟩
  rfl⟩

end GapReflexiveCoforkComparisons.Proofs
