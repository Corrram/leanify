import GapMonoidalComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoidalComparisons.Proofs
open GapMonoidalComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  let _ := A.2.2.1
  let _ := A.2.2.2.1
  exact one_mul A.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m b A
  exact A.comm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c m b A
  exact HopfObj.antipode_left A.X⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i b X Y
  exact b.braided X Y⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  rename_i P h c
  exact (P.2.2.2.isLimitWedge c).lift_self⟩

end GapMonoidalComparisons.Proofs
