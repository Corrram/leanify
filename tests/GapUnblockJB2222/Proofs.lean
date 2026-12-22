import GapUnblockJB2222.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2222.Proofs
open GapUnblockJB2222 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact @ZFSet.Definable.mk_out z.n z.f z.d (z.a z.x)⟩

end GapUnblockJB2222.Proofs
