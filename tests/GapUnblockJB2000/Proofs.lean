import GapUnblockJB2000.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2000.Proofs
open GapUnblockJB2000 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  change z.x ∈ z.d.decDom.X₀ ↔ _; rw [← z.d.ker_eq]; rfl⟩

end GapUnblockJB2000.Proofs
