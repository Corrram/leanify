import GapNonunitalStarFormulas.Article

namespace GapNonunitalStarFormulas.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.s
  let := D.a
  let := D.b
  let := D.e
  let := D.n
  let := D.g
  exact congrArg (Sigma.mk D) (NonUnitalStarRingHom.copy_eq (NonUnitalStarRingHom.ofClass D.f) D.u D.h)⟩

end GapNonunitalStarFormulas.Proofs
