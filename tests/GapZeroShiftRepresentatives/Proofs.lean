import GapZeroShiftRepresentatives.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapZeroShiftRepresentatives.Proofs
open GapZeroShiftRepresentatives Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.s
  exact (CategoryTheory.ShiftedHom.homEquiv (X := S.X) (Y := S.Y) S.m S.h).symm_apply_apply S.f⟩

end GapZeroShiftRepresentatives.Proofs
