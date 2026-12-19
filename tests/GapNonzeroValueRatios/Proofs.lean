import GapNonzeroValueRatios.Article

namespace GapNonzeroValueRatios.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.m
  let := D.n
  let := Classical.typeDecidableEq D.B
  exact congrArg (Sigma.mk D) (MonoidWithZeroHom.ValueGroup₀.mk_eq_of_ne_zero D.f D.r D.s D.h D.k)⟩

end GapNonzeroValueRatios.Proofs
