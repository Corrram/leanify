import GapPresievePresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresievePresentations.Proofs
open GapPresievePresentations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact ⟨A.2.2.2.2.2⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact fun i => Presieve.ofArrows.mk i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A B h
  exact fun i X f hf => Presieve.bindOfArrows.mk i f hf⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  let _ := A.2.2.2.2.2.down
  exact Presieve.pullback_singleton A.2.2.2.2.1 A.2.2.2.1⟩

end GapPresievePresentations.Proofs
