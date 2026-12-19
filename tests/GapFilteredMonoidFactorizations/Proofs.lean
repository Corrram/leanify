import GapFilteredMonoidFactorizations.Article

namespace GapFilteredMonoidFactorizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.j
  let := D.i
  exact congrArg (Sigma.mk D) ((MonCat.FilteredColimits.colimitCoconeIsColimit.{0,0} D.F).fac D.t D.v)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.j
  let := D.i
  exact congrArg (Sigma.mk D) ((AddMonCat.FilteredColimits.colimitCoconeIsColimit.{0,0} D.F).fac D.t D.v)⟩

end GapFilteredMonoidFactorizations.Proofs
