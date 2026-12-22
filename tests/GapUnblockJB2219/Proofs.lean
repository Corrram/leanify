import GapUnblockJB2219.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2219.Proofs
open GapUnblockJB2219 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.d; exact FirstOrder.Language.relMap_quotient_mk' z.s z.r z.a⟩

end GapUnblockJB2219.Proofs
