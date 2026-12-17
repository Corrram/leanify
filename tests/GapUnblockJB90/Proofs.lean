import GapUnblockJB90.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB90.Proofs
open GapUnblockJB90 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨m, j⟩ h
  cases j with
  | pointIndex a => exact (h ⟨a, rfl⟩).elim
  | circumcenterIndex => rfl⟩

end GapUnblockJB90.Proofs
