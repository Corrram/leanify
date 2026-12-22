import GapProjectiveLiftEquations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProjectiveLiftEquations.Proofs
open GapProjectiveLiftEquations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact (CategoryTheory.ProjectiveResolution.liftHomotopy A.f A.g A.k A.hg A.hk).comm A.n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact (CategoryTheory.ProjectiveResolution.liftHomotopyZero (P := A.P) (Q := A.Q) A.g A.hg).comm A.n⟩

end GapProjectiveLiftEquations.Proofs
