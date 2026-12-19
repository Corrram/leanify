import GapInjectiveResolutionFirstHomotopyComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInjectiveResolutionFirstHomotopyComponents.Proofs
open GapInjectiveResolutionFirstHomotopyComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  exact InjectiveResolution.comp_descHomotopyZeroOne (I := S.I) (J := S.J) S.f S.h⟩

end GapInjectiveResolutionFirstHomotopyComponents.Proofs
