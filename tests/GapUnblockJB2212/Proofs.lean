import GapUnblockJB2212.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2212.Proofs
open GapUnblockJB2212 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact z.d.exists_partition' z.n z.h z.hb (z.f z.x)⟩

end GapUnblockJB2212.Proofs
