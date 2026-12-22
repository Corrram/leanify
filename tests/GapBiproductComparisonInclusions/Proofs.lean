import GapBiproductComparisonInclusions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBiproductComparisonInclusions.Proofs
open GapBiproductComparisonInclusions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  let := S.a
  let := S.b
  exact CategoryTheory.Limits.biproduct.ι_map (fun j => (S.p j).hom) S.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  let := S.a
  let := S.b
  exact CategoryTheory.Limits.biproduct.ι_desc (f := S.F) (fun j => (S.p j).inv ≫ CategoryTheory.Limits.biproduct.ι S.G (S.e j)) S.i⟩

end GapBiproductComparisonInclusions.Proofs
