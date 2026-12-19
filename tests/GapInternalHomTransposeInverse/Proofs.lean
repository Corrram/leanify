import GapInternalHomTransposeInverse.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalHomTransposeInverse.Proofs
open GapInternalHomTransposeInverse Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.m
  exact ((S.t.closed S.X).adj.homEquiv S.Y S.Z).symm_apply_apply S.f⟩

end GapInternalHomTransposeInverse.Proofs
