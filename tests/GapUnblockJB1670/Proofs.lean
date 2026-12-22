import GapUnblockJB1670.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1670.Proofs
open GapUnblockJB1670 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.pc
  exact congrArg z.f (map_mul (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.pc
  exact map_one (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y)⟩

end GapUnblockJB1670.Proofs
