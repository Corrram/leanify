import GapDiagramRepresentingIsomorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagramRepresentingIsomorphisms.Proofs
open GapDiagramRepresentingIsomorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact (CategoryTheory.Limits.limYoneda (J := A.1) (C := C)).hom_inv_id_app A.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact (CategoryTheory.Limits.colimCoyoneda (J := A.1) (C := C)).hom_inv_id_app (Opposite.op A.2)⟩

end GapDiagramRepresentingIsomorphisms.Proofs
