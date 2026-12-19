import GapCommutativeGroupUnderlyingCones.Article

namespace GapCommutativeGroupUnderlyingCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,s,k⟩
  exact (CommGrpCat.forget₂CommMon_preservesLimitsAux F).fac s k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,s,k⟩
  exact (AddCommGrpCat.forget₂AddCommMon_preservesLimitsAux F).fac s k⟩

end GapCommutativeGroupUnderlyingCones.Proofs
