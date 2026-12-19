import GapLocalizerArrowComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizerArrowComparisons.Proofs
open GapLocalizerArrowComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  exact A.F.functor.asEquivalence.unitIso.hom_inv_id_app A.f.left⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  exact (CategoryTheory.Arrow.isoOfNatIso A.F.functor.asEquivalence.unitIso A.f).hom_inv_id⟩

end GapLocalizerArrowComparisons.Proofs
