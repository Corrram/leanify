import GapGroupColimitQuotientLifts.Article

namespace GapGroupColimitQuotientLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,e,F,x⟩
  exact (AddCommGrpCat.Colimits.quotQuotUliftAddEquiv.{0} F).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,e,F,x⟩
  exact (AddCommGrpCat.Colimits.quotQuotUliftAddEquiv.{0} F).symm_apply_apply x⟩

end GapGroupColimitQuotientLifts.Proofs
