import GapDiscreteAdjunctions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiscreteAdjunctions.Proofs
open GapDiscreteAdjunctions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  obtain ⟨I, F⟩ := A
  exact congrArg (Sigma.mk I) (Equiv.apply_symm_apply (CategoryTheory.Cat.typeToCatObjectsAdj.homEquiv I (CategoryTheory.Cat.of C)) F)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  obtain ⟨I, F⟩ := A
  exact congrArg (Sigma.mk I) (Equiv.symm_apply_apply (CategoryTheory.Cat.typeToCatObjectsAdj.homEquiv I (CategoryTheory.Cat.of C)) F)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A
  obtain ⟨I, F⟩ := A
  exact congrArg (Sigma.mk I) (Equiv.symm_apply_apply (CategoryTheory.Cat.connectedComponentsTypeToCatAdj.homEquiv (CategoryTheory.Cat.of C) I) F)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c A
  obtain ⟨I, F⟩ := A
  exact congrArg (Sigma.mk I) (Equiv.apply_symm_apply (CategoryTheory.Cat.connectedComponentsTypeToCatAdj.homEquiv (CategoryTheory.Cat.of C) I) F)⟩

end GapDiscreteAdjunctions.Proofs
