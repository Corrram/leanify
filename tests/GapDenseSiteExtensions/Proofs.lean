import GapDenseSiteExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseSiteExtensions.Proofs
open GapDenseSiteExtensions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.l
  exact CategoryTheory.Functor.IsCoverDense.sheafHom_restrict_eq S.α⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.d
  let := S.l
  exact (CategoryTheory.Functor.IsCoverDense.Types.presheafIso S.e).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC S
  let := S.d
  let := S.l
  exact (CategoryTheory.Functor.IsCoverDense.Types.presheafIso S.e).inv_hom_id⟩

end GapDenseSiteExtensions.Proofs
