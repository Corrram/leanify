import GapSlicePullbackProjections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSlicePullbackProjections.Proofs
open GapSlicePullbackProjections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ : CategoryTheory.Limits.HasPullbacksAlong S.g := fun f => S.h f
  exact CategoryTheory.IsPullback.isoOverPullback_hom_left_comp_snd S.sq⟩

end GapSlicePullbackProjections.Proofs
