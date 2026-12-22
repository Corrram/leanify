import GapSliceSheafComposition.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSliceSheafComposition.Proofs
open GapSliceSheafComposition Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact (((CategoryTheory.sheafSections (S.J.over S.X) C).obj (Opposite.op S.T)).mapIso ((S.J.overMapPullbackComp C S.f S.g).app S.F)).isIso_hom⟩

end GapSliceSheafComposition.Proofs
