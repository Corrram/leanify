import GapSplitDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSplitDiagrams.Proofs
open GapSplitDiagrams Leanify.Types CategoryTheory

theorem universalFork {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCEqualizerOf C) :
    JFSCEqualizerUniversalOf T := ⟨T.2.2.2.2.2.2.isEqualizer⟩
theorem universalCofork {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCCoequalizerOf C) :
    JFSCCoequalizerUniversalOf T := ⟨T.2.2.2.2.2.2.isCoequalizer⟩
theorem reflexiveCondition {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCReflexiveOf C) :
    JFSCLeftOf T = JFSCRightOf T := T.2.condition
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply universalFork⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply universalCofork⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  apply reflexiveCondition⟩

end GapSplitDiagrams.Proofs
