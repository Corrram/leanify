import GapOrderedMonoidZeroMapDescriptions.Article

namespace GapOrderedMonoidZeroMapDescriptions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.s
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) (OrderMonoidWithZeroHom.copy_eq D.e D.f D.h)⟩

end GapOrderedMonoidZeroMapDescriptions.Proofs
