import GapLinearArrowBalance.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLinearArrowBalance.Proofs
open GapLinearArrowBalance Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.r
  let := S.a
  exact (S.t.smul_comp S.X S.Y S.Z S.x S.f S.g).trans (S.t.comp_smul S.X S.Y S.Z S.f S.x S.g).symm⟩

end GapLinearArrowBalance.Proofs
