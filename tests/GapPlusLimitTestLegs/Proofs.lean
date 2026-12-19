import GapPlusLimitTestLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPlusLimitTestLegs.Proofs
open GapPlusLimitTestLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact CategoryTheory.Limits.Multiequalizer.lift_ι _ _ _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  exact CategoryTheory.GrothendieckTopology.liftToPlusObjLimitObj_fac (J := A.J) A.F A.X A.S A.k⟩

end GapPlusLimitTestLegs.Proofs
