import GapShiftTwists.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftTwists.Proofs
open GapShiftTwists Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.2.1
  exact A.2.2.z_zero_right⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A B h
  let _ := B.1.2.1
  exact fun x => ⟨(B.1.2.2.shiftIso x).app B.2⟩⟩

end GapShiftTwists.Proofs
