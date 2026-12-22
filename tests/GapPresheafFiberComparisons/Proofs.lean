import GapPresheafFiberComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresheafFiberComparisons.Proofs
open GapPresheafFiberComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact (CategoryTheory.GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone.{0} A.p (J := A.J) A.hp A.P).desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Presheaf.sheafificationIsoImagePresheaf A.J A.P).hom_inv_id⟩

end GapPresheafFiberComparisons.Proofs
