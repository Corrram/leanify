import GapPresheafSliceUnits.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresheafSliceUnits.Proofs
open GapPresheafSliceUnits Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (CategoryTheory.OverPresheafAux.unitAux A.2).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Functor.Elements.shrinkYonedaCompWhiskeringLeftObjπCompColimIso A.1).inv_hom_id_app A.2⟩

end GapPresheafSliceUnits.Proofs
