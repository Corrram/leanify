import GapUnblockJB2218.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2218.Proofs
open GapUnblockJB2218 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.d; exact FirstOrder.Language.funMap_quotient_mk' z.s z.f z.a⟩

end GapUnblockJB2218.Proofs
