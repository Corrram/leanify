import GapUnblockJB1490.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1490.Proofs
open GapUnblockJB1490 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact congrArg (fun U : Filter (E × E) => {y : E | ∀ r ∈ U, (z.x,y) ∈ r}) z.hu⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact UniformSpace.Core.ext z.hu⟩

end GapUnblockJB1490.Proofs
