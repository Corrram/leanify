import GapDiagramFiberRepresentatives.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramFiberRepresentatives.Proofs
open GapDiagramFiberRepresentatives Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := Leanify.Types.JFFibQInitial A.1
  exact CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective A.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  exact ⟨A.2.2.2.1, A.2.2.2.2, rfl⟩⟩

end GapDiagramFiberRepresentatives.Proofs
