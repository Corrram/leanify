import GapUnblockJB169.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB169.Proofs
open GapUnblockJB169 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro c
  exact fun _ h => (Function.locallyFinsupp.locallyFiniteSupport c.2).finite_inter_support_of_isCompact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact (AlgebraicGeometry.Etale.iff_smoothOfRelativeDimension_zero _).mp f.2.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro D
  exact D.2.2.2.domain⟩

end GapUnblockJB169.Proofs
