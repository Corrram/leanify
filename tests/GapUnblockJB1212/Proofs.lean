import GapUnblockJB1212.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1212.Proofs
open GapUnblockJB1212 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ z
  exact z.P.wordProd_append z.l z.r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ z
  exact z.P.wordProd_invRev z.l⟩

end GapUnblockJB1212.Proofs
