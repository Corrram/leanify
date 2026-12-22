import GapEquivalenceQuasiInverses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEquivalenceQuasiInverses.Proofs
open GapEquivalenceQuasiInverses Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.2.property
  exact inferInstanceAs (CategoryTheory.Functor.EssSurj A.2.val.inv)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.2.property
  exact inferInstanceAs (CategoryTheory.IsIso A.2.val.asEquivalence.counit)⟩

end GapEquivalenceQuasiInverses.Proofs
