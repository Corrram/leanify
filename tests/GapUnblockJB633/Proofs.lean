import GapUnblockJB633.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB633.Proofs
open GapUnblockJB633 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro F _ z
  classical
  exact Projectivization.cross_comm z.p z.q⟩

end GapUnblockJB633.Proofs
