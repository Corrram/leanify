import GapUnblockJB49.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB49.Proofs
open GapUnblockJB49 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y G H f ⟨c, rfl⟩
  exact c.injective⟩

end GapUnblockJB49.Proofs
