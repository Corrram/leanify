import GapUnblockJB117.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB117.Proofs
open GapUnblockJB117 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D
  exact inferInstanceAs (SecondCountableTopology D.cone.pt)⟩

end GapUnblockJB117.Proofs
