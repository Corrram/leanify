import GapProjectiveExtRepresentatives.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProjectiveExtRepresentatives.Proofs
open GapProjectiveExtRepresentatives Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h S
  let := S.h
  exact S.R.neg_extMk S.f (S.n+1) rfl S.w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h S
  let := S.h
  exact (S.R.extEquivCohomologyClass (Y := S.Y) (n := S.n)).symm_apply_apply _⟩

end GapProjectiveExtRepresentatives.Proofs
