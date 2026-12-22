import GapSumAssociationRestrictions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSumAssociationRestrictions.Proofs
open GapSumAssociationRestrictions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.d
  exact (CategoryTheory.Sum.associativityFunctorEquivNaturalityFunctorIso (A := S.A) (A' := S.B) (B := C) S.D).hom_inv_id_app S.F⟩

end GapSumAssociationRestrictions.Proofs
