import GapLeftDerivedHomotopyComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeftDerivedHomotopyComponents.Proofs
open GapLeftDerivedHomotopyComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.c
  let := S.r
  let := S.d
  let := S.b
  let := S.f
  let := S.g
  exact ProjectiveResolution.leftDerivedToHomotopyCategory_app_eq S.t S.P⟩

end GapLeftDerivedHomotopyComponents.Proofs
