import GapPresieveSectionPullbackCompatibility.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresieveSectionPullbackCompatibility.Proofs
open GapPresieveSectionPullbackCompatibility Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  exact (Presieve.Arrows.pullbackCompatible_iff S.P S.f _).mp (Presieve.Arrows.toCompatible S.P S.f S.s).property⟩

end GapPresieveSectionPullbackCompatibility.Proofs
