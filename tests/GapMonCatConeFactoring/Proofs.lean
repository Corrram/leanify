import GapMonCatConeFactoring.Article

namespace GapMonCatConeFactoring.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,t,i⟩
  exact (MonCat.HasLimits.limitConeIsLimit F).fac t i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,t,i⟩
  exact (AddMonCat.HasLimits.limitConeIsLimit F).fac t i⟩

end GapMonCatConeFactoring.Proofs
