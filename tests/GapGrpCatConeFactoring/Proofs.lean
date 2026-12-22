import GapGrpCatConeFactoring.Article

namespace GapGrpCatConeFactoring.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,t,i⟩
  exact (GrpCat.limitConeIsLimit F).fac t i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,t,i⟩
  exact (AddGrpCat.limitConeIsLimit F).fac t i⟩

end GapGrpCatConeFactoring.Proofs
