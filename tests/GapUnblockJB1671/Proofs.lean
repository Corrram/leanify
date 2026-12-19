import GapUnblockJB1671.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1671.Proofs
open GapUnblockJB1671 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.pc
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.pc
  exact map_inv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) _⟩

end GapUnblockJB1671.Proofs
