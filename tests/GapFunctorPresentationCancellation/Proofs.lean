import GapFunctorPresentationCancellation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorPresentationCancellation.Proofs
open GapFunctorPresentationCancellation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.t.effectiveEpi
  exact ⟨S.h, (cancel_epi S.t.f).mp S.h⟩⟩

end GapFunctorPresentationCancellation.Proofs
