import GapDirectedStarExtensions.Article

namespace GapDirectedStarExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.s
  let := D.a
  let := D.b
  let := D.c
  let := D.d
  let := D.e
  let := D.g
  let := D.j
  let := D.k
  let := D.l
  let : Nonempty D.I := ⟨D.i⟩
  exact congrArg (Sigma.mk D) (NonUnitalStarSubalgebra.iSupLift_inclusion (dir := D.dir) (hf := D.hf) (hT := rfl) D.x (le_iSup D.K D.i))⟩

end GapDirectedStarExtensions.Proofs
