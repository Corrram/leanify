import GapUnblockJB1224.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1224.Proofs
open GapUnblockJB1224 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.m
  let _ := z.a
  let _ := z.s
  exact tangentCoordChange_comp ⟨⟨z.hx,z.hy⟩,z.ht⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.m
  let _ := z.a
  let _ := z.s
  exact tangentCoordChange_self z.hx⟩

end GapUnblockJB1224.Proofs
