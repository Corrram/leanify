import GapProjectiveHomotopySteps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProjectiveHomotopySteps.Proofs
open GapProjectiveHomotopySteps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a S
  exact CategoryTheory.ProjectiveResolution.liftHomotopyZeroOne_comp S.f S.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c a S
  exact CategoryTheory.ProjectiveResolution.liftHomotopyZeroSucc_comp S.f S.n S.g S.k S.w⟩

end GapProjectiveHomotopySteps.Proofs
