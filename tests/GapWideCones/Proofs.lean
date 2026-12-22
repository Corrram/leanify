import GapWideCones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWideCones.Proofs
open GapWideCones Leanify.Types CategoryTheory

theorem wideCondition {C : Type} [Leanify.Types.SmallCategory C] (T : JFSCWideOf C) :
    JFSCWideCommOf T := fun i => T.2.2.2.2.condition i
theorem leafVertex {C : Type} [Leanify.Types.SmallCategory C] (i : JFSCWideVertexOf C)
    (h : ¬ JFSCCenterOf i) : JFSCLeafOf i := by
  rcases i with ⟨T, i⟩
  cases i
  · exact (h rfl).elim
  · exact ⟨_,rfl⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply wideCondition⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact leafVertex _ h⟩

end GapWideCones.Proofs
