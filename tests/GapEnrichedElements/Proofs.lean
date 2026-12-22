import GapEnrichedElements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnrichedElements.Proofs
open GapEnrichedElements Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m A
  obtain ⟨D,e,X,Y,f⟩ := A
  dsimp only [JFEnEQElementOf, JFEnEQArrowOf]
  rw [Equiv.symm_apply_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m B
  obtain ⟨D,e,X,Y,f⟩ := B
  dsimp only [JFEnEQElementOf, JFEnEQArrowOf]
  rw [Equiv.apply_symm_apply]⟩

end GapEnrichedElements.Proofs
