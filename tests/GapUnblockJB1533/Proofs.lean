import GapUnblockJB1533.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1533.Proofs
open GapUnblockJB1533 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.tb
  let _ := z.tf
  exact z.e.coe_fst z.x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tb
  let _ := z.tf
  exact z.e.toOpenPartialHomeomorph.left_inv z.x.property⟩

end GapUnblockJB1533.Proofs
