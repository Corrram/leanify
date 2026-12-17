import GapUnblockJB66.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB66.Proofs
open GapUnblockJB66 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X G d rfl x rfl y rfl
  exact d.2.adj⟩

end GapUnblockJB66.Proofs
