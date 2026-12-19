import GapUnblockJB588.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB588.Proofs
open GapUnblockJB588 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  let _ := p.fd
  exact p.h.apply_eigenvectorBasis rfl p.i⟩

end GapUnblockJB588.Proofs
