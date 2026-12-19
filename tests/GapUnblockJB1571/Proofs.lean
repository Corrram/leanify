import GapUnblockJB1571.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1571.Proofs
open GapUnblockJB1571 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.po
  exact z.h.2 z.y z.hy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.po
  exact fun u hu => le_antisymm (hu.2 _ z.h.1) (z.h.2 _ hu.1)⟩

end GapUnblockJB1571.Proofs
