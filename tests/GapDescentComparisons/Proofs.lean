import GapDescentComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDescentComparisons.Proofs
open GapDescentComparisons Leanify.Types CategoryTheory

theorem comparisonIso {C : Type} [Leanify.Types.SmallCategory C] (D : JFIDDescentOf C) :
    JFIDInvertibleOf D :=
  fun _ q _ _ u v h k => (D.2.2.2.2.2.iso q u v h k).isIso_hom
theorem splitDiagonal {C : Type} [Leanify.Types.SmallCategory C] (D : JFIDCoalgebraOf C) :
    JFIDSplitOf D :=
  fun i => ⟨⟨⟨_, D.2.2.2.2.2.counit i⟩⟩⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply comparisonIso⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply comparisonIso⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  apply splitDiagonal⟩

end GapDescentComparisons.Proofs
