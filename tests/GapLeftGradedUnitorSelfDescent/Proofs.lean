import GapLeftGradedUnitorSelfDescent.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeftGradedUnitorSelfDescent.Proofs
open GapLeftGradedUnitorSelfDescent Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.z
  let := S.d
  let := S.h
  let := S.q
  exact (GradedObject.mapBifunctorLeftUnitorCofanIsColimit S.F S.X S.e S.p S.u S.Y S.j).desc_self⟩

end GapLeftGradedUnitorSelfDescent.Proofs
