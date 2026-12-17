import GapParallelFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapParallelFamilies.Proofs
open GapParallelFamilies Leanify.Types CategoryTheory

theorem tridentCondition {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCTridentOf C) :
    JFSCTridentCommOf T := fun i j => T.2.2.2.2.condition i j
theorem cotridentCondition {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCCotridentOf C) :
    JFSCCotridentCommOf T := fun i j => T.2.2.2.2.condition i j
theorem tridentVertex {C : Type} [Leanify.Types.SmallCategory C] (i : JFSCTridentVertexOf C)
    (h : ¬ JFSCTridentSourceOf i) : JFSCTridentTargetOf i := by
  rcases i with ⟨T, i⟩
  cases i
  · exact (h rfl).elim
  · rfl
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply tridentCondition⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply cotridentCondition⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  exact tridentVertex _ h⟩

end GapParallelFamilies.Proofs
