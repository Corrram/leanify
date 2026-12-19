import GapUnblockJB2207.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2207.Proofs
open GapUnblockJB2207 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.q; let _ := z.d; exact ⟨default, trivial, fun _ _ => Subsingleton.elim _ _⟩⟩

end GapUnblockJB2207.Proofs
