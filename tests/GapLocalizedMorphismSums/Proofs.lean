import GapLocalizedMorphismSums.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizedMorphismSums.Proofs
open GapLocalizedMorphismSums Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.cat
  let _ := A.pre
  let _ := A.loc
  let _ := A.frac
  exact fun X Y e f => CategoryTheory.Localization.Preadditive.add_eq_add A.W A.u A.v e f A.f A.g⟩

end GapLocalizedMorphismSums.Proofs
