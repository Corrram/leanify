import GapUnblockJB64.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB64.Proofs
open GapUnblockJB64 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ μ C E ⟨rfl, _⟩
  exact E.2.2.sigmaFinite⟩

end GapUnblockJB64.Proofs
