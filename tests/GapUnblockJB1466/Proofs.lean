import GapUnblockJB1466.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1466.Proofs
open GapUnblockJB1466 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ord
  let _ := z.ot
  let _ := z.bd
  exact Set.preimage_image_eq _ WithTop.coe_injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  rfl⟩

end GapUnblockJB1466.Proofs
