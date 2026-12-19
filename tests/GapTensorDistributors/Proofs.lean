import GapTensorDistributors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTensorDistributors.Proofs
open GapTensorDistributors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c p m a b A
  let _ := A.fin
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.leftDistributor A.X A.F).hom)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c p m a b A
  let _ := A.fin
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.rightDistributor A.F A.X).hom)⟩

end GapTensorDistributors.Proofs
