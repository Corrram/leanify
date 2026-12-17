import GapUnblockJB183.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB183.Proofs
open GapUnblockJB183 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ U
  exact U.property.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ p
  exact Module.End.HasEigenvalue.exists_hasEigenvector p.2.property⟩

end GapUnblockJB183.Proofs
