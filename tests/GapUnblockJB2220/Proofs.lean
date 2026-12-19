import GapUnblockJB2220.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2220.Proofs
open GapUnblockJB2220 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rw [← z.h]; exact @FirstOrder.Ring.CompatibleRing.funMap_add E _ _ _ _ _ z.d z.a⟩

end GapUnblockJB2220.Proofs
