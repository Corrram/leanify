import GapProjectiveDegreeZeroComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProjectiveDegreeZeroComponents.Proofs
open GapProjectiveDegreeZeroComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.h
  let := S.b
  let := S.p
  exact CategoryTheory.ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero' S.P S.F⟩

end GapProjectiveDegreeZeroComponents.Proofs
