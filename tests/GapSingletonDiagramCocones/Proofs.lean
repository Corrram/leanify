import GapSingletonDiagramCocones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSingletonDiagramCocones.Proofs
open GapSingletonDiagramCocones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  exact (CategoryTheory.Limits.Types.isConnected_iff_isColimit_pUnitCocone.{0} A).symm⟩

end GapSingletonDiagramCocones.Proofs
