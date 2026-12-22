import GapFrobeniusAdjunctionComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFrobeniusAdjunctionComponents.Proofs
open GapFrobeniusAdjunctionComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.b
  let := S.p
  let := S.f
  let := S.g
  exact frobeniusMorphism_iso_of_preserves_binary_products S.F S.h S.X⟩

end GapFrobeniusAdjunctionComponents.Proofs
