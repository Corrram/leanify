import GapDerivedTransformationComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDerivedTransformationComponents.Proofs
open GapDerivedTransformationComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.loc
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.Functor.leftDerivedNatTrans_app A.P A.Q A.a A.b A.W A.t A.X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.loc
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.Functor.rightDerivedNatTrans_app A.P A.Q A.a A.b A.W A.t A.X⟩

end GapDerivedTransformationComponents.Proofs
