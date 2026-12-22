import GapUnblockJB1215.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1215.Proofs
open GapUnblockJB1215 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact DiffeologicalSpace.self_subset_toPlots_generateFrom z.s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (DiffeologicalSpace.giGenerateFrom z.X).gc z.s z.d⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (DiffeologicalSpace.giGenerateFrom z.X).gc.l_sup⟩

end GapUnblockJB1215.Proofs
