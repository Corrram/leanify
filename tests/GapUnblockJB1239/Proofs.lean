import GapUnblockJB1239.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1239.Proofs
open GapUnblockJB1239 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.dim
  exact z.o.rightAngleRotationAux₂.norm_map z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.dim
  exact congrFun (z.o.coe_basisRightAngleRotation z.x z.h) 0⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.dim
  exact congrFun (z.o.coe_basisRightAngleRotation z.x z.h) 1⟩

end GapUnblockJB1239.Proofs
