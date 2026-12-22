import GapReindexedEqualityTransportNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReindexedEqualityTransportNaturality.Proofs
open GapReindexedEqualityTransportNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  let := S.d
  exact (CategoryTheory.Pi.eqToEquivalenceFunctorIso S.D S.f S.h).hom.naturality S.g⟩

end GapReindexedEqualityTransportNaturality.Proofs
