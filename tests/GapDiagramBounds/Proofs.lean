import GapDiagramBounds.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramBounds.Proofs
open GapDiagramBounds Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i D
  exact D.2.hW⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i T D X h
  rcases h with ⟨rfl,rfl⟩
  exact T.2.toDiagram.src T.2.isTerminal.prop_id⟩

end GapDiagramBounds.Proofs
