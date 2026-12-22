import GapDenseRestrictionExtension.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseRestrictionExtension.Proofs
open GapDenseRestrictionExtension Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.dense
  let _ := S.full
  exact congrArg (fun f : S.F ⟶ S.H.obj => f.app (Opposite.op S.X)) ((CategoryTheory.Functor.IsCoverDense.restrictHomEquivHom (G := S.G) (ℱ := S.F) (ℱ' := S.H)).apply_symm_apply S.a)⟩

end GapDenseRestrictionExtension.Proofs
