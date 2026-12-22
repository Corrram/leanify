import GapUnblockJB1267.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1267.Proofs
open GapUnblockJB1267 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.c.toTopologicalSpace
  exact (z.c.openPartialHomeomorph z.e z.h).open_target⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.c.toTopologicalSpace
  exact (z.c.openPartialHomeomorph z.e z.h).left_inv z.hx⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  let _ := z.c.toTopologicalSpace
  exact (z.c.openPartialHomeomorph z.e z.h).continuousOn⟩

end GapUnblockJB1267.Proofs
