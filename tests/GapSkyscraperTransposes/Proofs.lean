import GapSkyscraperTransposes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSkyscraperTransposes.Proofs
open GapSkyscraperTransposes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  obtain ⟨J,p,P,M,f⟩ := A
  dsimp only [JFSkyQRecoverOf, JFSkyQTransposeOf]
  rw [Equiv.symm_apply_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c B
  obtain ⟨J,p,P,M,f⟩ := B
  dsimp only [JFSkyQRecoverOf, JFSkyQTransposeOf]
  rw [Equiv.apply_symm_apply]⟩

end GapSkyscraperTransposes.Proofs
