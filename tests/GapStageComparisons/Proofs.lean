import GapStageComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStageComparisons.Proofs
open GapStageComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.2.validLift.inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.2.validLift.inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact A.2.2.2.2.2.2.makesLimit.lift_self⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact A.2.2.2.2.2.2.makesColimit.desc_self⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  rename_i T h
  let _ := T.2.2.2.1.lin
  let _ := T.2.2.2.1.bot
  let _ := T.2.2.2.1.succ
  let _ := T.2.2.2.1.wf
  exact T.2.2.2.2.isColimit.desc_self⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C hC A
  let _ := A.2.2.2.1.lin
  let _ := A.2.2.2.1.bot
  let _ := A.2.2.2.1.succ
  let _ := A.2.2.2.1.wf
  exact A.2.2.2.2.2.fac⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C hC A
  let _ := A.1.lin
  let _ := A.1.bot
  exact A.2.2.2.2.2.2.2.2.2.w₂⟩

end GapStageComparisons.Proofs
