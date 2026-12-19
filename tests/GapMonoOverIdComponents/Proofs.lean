import GapMonoOverIdComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoOverIdComponents.Proofs
open GapMonoOverIdComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  apply (cancel_mono S.A.arrow).1
  exact (((MonoOver.mapId S.X).hom.app S.A).hom.w).trans ((Category.comp_id S.A.arrow).trans (Category.id_comp S.A.arrow).symm)⟩

end GapMonoOverIdComponents.Proofs
