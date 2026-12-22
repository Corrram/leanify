import GapBicategoricalAdjointLeftExtensionFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoricalAdjointLeftExtensionFactorizations.Proofs
open GapBicategoricalAdjointLeftExtensionFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact Bicategory.LeftExtension.IsKan.fac (Bicategory.LeftExtension.isKanOfWhiskerLeftAdjoint S.H S.adj) S.s⟩

end GapBicategoricalAdjointLeftExtensionFactorizations.Proofs
