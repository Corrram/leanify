import GapUnblockJB2165.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2165.Proofs
open GapUnblockJB2165 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact @Topology.CWComplex.continuousOn E _ z.s z.d z.n z.i⟩

end GapUnblockJB2165.Proofs
