import GapNonunitalStarValues.Article

namespace GapNonunitalStarValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  let := D.b
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) (map_star D.f D.v)⟩

end GapNonunitalStarValues.Proofs
