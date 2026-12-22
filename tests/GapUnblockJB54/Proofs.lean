import GapUnblockJB54.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB54.Proofs
open GapUnblockJB54 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X K E ⟨_, rfl⟩
  exact E.2.2.mem₀⟩

end GapUnblockJB54.Proofs
