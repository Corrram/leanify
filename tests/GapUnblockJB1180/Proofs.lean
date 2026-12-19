import GapUnblockJB1180.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1180.Proofs
open GapUnblockJB1180 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg (fun q : PMF z.Y ↦ q z.y) (PMF.bindOnSupport_eq_bind z.p z.g)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact PMF.bindOnSupport_eq_bind z.p z.g⟩

end GapUnblockJB1180.Proofs
