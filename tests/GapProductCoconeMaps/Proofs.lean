import GapProductCoconeMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProductCoconeMaps.Proofs
open GapProductCoconeMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  exact (CategoryTheory.Limits.coconePointwiseProductIso A.F A.e).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  exact (CategoryTheory.Limits.evaluationCoconePointwiseProductIso A.F A.X A.t).hom_inv_id⟩

end GapProductCoconeMaps.Proofs
