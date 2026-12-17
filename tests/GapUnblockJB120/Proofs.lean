import GapUnblockJB120.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB120.Proofs
open GapUnblockJB120 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro H i j h
  exact H.shape_δ i j h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro H
  exact (Leanify.Types.JBTopStartOf (Leanify.Types.JBAmbientHomotopyOf H)).2.2.hom.continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros
  rfl⟩

end GapUnblockJB120.Proofs
