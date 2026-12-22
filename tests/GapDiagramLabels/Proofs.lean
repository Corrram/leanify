import GapDiagramLabels.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramLabels.Proofs
open GapDiagramLabels Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  exact JFDLzPairwiseEquivOf.symm_apply_apply A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  exact JFDLzMulticospanEquivOf.symm_apply_apply A⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A
  exact JFDLzMultispanEquivOf.symm_apply_apply A⟩

end GapDiagramLabels.Proofs
