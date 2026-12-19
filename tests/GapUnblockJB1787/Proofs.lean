import GapUnblockJB1787.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1787.Proofs
open GapUnblockJB1787 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  exact map_add _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  exact map_mul _ _ _⟩

end GapUnblockJB1787.Proofs
