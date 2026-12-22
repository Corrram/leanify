import GapImageComparisonIsomorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapImageComparisonIsomorphisms.Proofs
open GapImageComparisonIsomorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.eq
  let _ := A.src
  let _ := A.strong
  let _ := A.tgt
  let _ := @Leanify.Types.JFImPrQInputs.pb C _ A
  let _ := @Leanify.Types.JFImPrQInputs.po C _ A
  exact CategoryTheory.PreservesImage.factorThruImage_comp_hom A.F A.f⟩

end GapImageComparisonIsomorphisms.Proofs
