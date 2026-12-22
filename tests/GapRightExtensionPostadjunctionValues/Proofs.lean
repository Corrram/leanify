import GapRightExtensionPostadjunctionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightExtensionPostadjunctionValues.Proofs
open GapRightExtensionPostadjunctionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  exact ((Adjunction.rightExtensionPostcompose₂ S.a S.F S.L).homEquiv S.X S.Y).symm_apply_apply⟩

end GapRightExtensionPostadjunctionValues.Proofs
