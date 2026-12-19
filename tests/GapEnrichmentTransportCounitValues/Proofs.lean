import GapEnrichmentTransportCounitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnrichmentTransportCounitValues.Proofs
open GapEnrichmentTransportCounitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.m
  let := S.n
  let := S.l
  exact ((TransportEnrichment.ofOrdinaryEnrichedCategoryEquiv C S.F).counitIso.app S.X).hom_inv_id⟩

end GapEnrichmentTransportCounitValues.Proofs
