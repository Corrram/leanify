import GapMultivariableLocalization.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMultivariableLocalization.Proofs
open GapMultivariableLocalization Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c T
  exact ((T.2.2.2.2.iso.app T.1.x).app T.2.1.x).isIso_hom⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c T
  exact (((T.2.2.2.2.2.iso.app T.1.x).app T.2.1.x).app T.2.2.1.x).isIso_hom⟩

end GapMultivariableLocalization.Proofs
