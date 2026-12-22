import GapTransfiniteStages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteStages.Proofs
open GapTransfiniteStages Leanify.Types CategoryTheory

attribute [local instance] JFCellShape.lin JFCellShape.bot JFCellShape.succ JFCellShape.wf
theorem comparisonIso {C : Type} [Leanify.Types.SmallCategory C] (T : JFPDnTransfiniteOf C) :
    IsIso (JFPDnInitialOf T) := T.2.2.2.2.isoBot.isIso_hom
theorem iterationStart {C : Type} [Leanify.Types.SmallCategory C] (T : JFPDnIterOf C) :
    JFPDnZeroOf T = JFPDnStartOf T := by
  let := T.limits
  exact T.stages.obj_bot
theorem smallSquare {C : Type} [Leanify.Types.SmallCategory C] (T : JFPDnSquareOf C) :
    JFPDnSquareCommOf T := T.2.2.2.2.2.2.2.w
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply comparisonIso⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply iterationStart⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  apply smallSquare⟩

end GapTransfiniteStages.Proofs
