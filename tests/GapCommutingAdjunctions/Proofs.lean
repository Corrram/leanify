import GapCommutingAdjunctions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCommutingAdjunctions.Proofs
open GapCommutingAdjunctions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  let _ := A.add
  let _ := A.sc
  let _ := A.sd
  let _ := A.left
  let _ := A.right
  exact CategoryTheory.Adjunction.CommShift.mk' A.adj A.I h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  let _ := A.add
  let _ := A.sc
  let _ := A.sd
  let _ := A.left
  let _ := A.right
  exact CategoryTheory.Equivalence.CommShift.mk' A.adj A.I h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A h
  let _ := A.add
  let _ := A.sc
  let _ := A.sd
  exact CategoryTheory.Adjunction.CommShift.compatibilityCounit_of_compatibilityUnit A.adj A.l A.r h⟩

end GapCommutingAdjunctions.Proofs
