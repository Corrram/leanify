import GapShrunkenSieveMembership.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShrunkenSieveMembership.Proofs
open GapShrunkenSieveMembership Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  change S.R (shrinkYonedaObjObjEquiv.{0} ((shrinkYonedaObjObjEquiv.{0} (Y := Opposite.op S.Y)).symm S.f)) at h
  simpa only [Equiv.apply_symm_apply] using h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S h
  change S.R (shrinkYonedaObjObjEquiv.{0} ((shrinkYonedaObjObjEquiv.{0} (Y := Opposite.op S.Y)).symm S.f))
  simpa only [Equiv.apply_symm_apply] using h⟩

end GapShrunkenSieveMembership.Proofs
