import GapLeftDerivedComparisonNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeftDerivedComparisonNaturality.Proofs
open GapLeftDerivedComparisonNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  let := S.p
  let := S.q
  exact (Functor.leftDerivedUnique (L := S.L) (F := S.F) (α := S.u) (α'₂ := S.v) (W := S.W) S.H S.G).hom.naturality S.f⟩

end GapLeftDerivedComparisonNaturality.Proofs
