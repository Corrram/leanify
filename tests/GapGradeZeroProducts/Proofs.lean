import GapGradeZeroProducts.Article

namespace GapGradeZeroProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.i
  let := D.g
  exact congrArg (Sigma.mk D) (map_mul (GradedMonoid.mkZeroMonoidHom D.A) D.v D.w)⟩

end GapGradeZeroProducts.Proofs
