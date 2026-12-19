import GapAdmissibleSubstitutions.Article

namespace GapAdmissibleSubstitutions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  let _ := x.1.2.1
  exact congrArg (Sigma.mk x.1) (MvPowerSeries.subst_X (R := R) x.1.2.2.2.2.property x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _
  exact x.1.2.2.2.2.property.const_coeff x.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  let _ := x.1.2.1
  exact congrArg (Sigma.mk x.1) (congrFun (MvPowerSeries.coe_substAlgHom (R := R) x.1.2.2.2.2.property) x.2)⟩

end GapAdmissibleSubstitutions.Proofs
