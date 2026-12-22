import GapHomologyMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomologyMaps.Proofs
open GapHomologyMaps Leanify.Types CategoryTheory

theorem uniqueLeft {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C]
    {f : JFLeftSCMorphismOf C} {M N : JFLeftSCMapsOf C}
    (hm : JFLeftSCMapsForOf f M) (hn : JFLeftSCMapsForOf f N) : M = N := by
  obtain ⟨g, M⟩ := M
  obtain ⟨h, N⟩ := N
  change g = f at hm
  change h = f at hn
  subst g h
  rw [Subsingleton.elim M N]


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h N k
  exact uniqueLeft h k⟩

theorem uniqueRight {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C]
    {f : JFRightSCMorphismOf C} {M N : JFRightSCMapsOf C}
    (hm : JFRightSCMapsForOf f M) (hn : JFRightSCMapsForOf f N) : M = N := by
  obtain ⟨g, M⟩ := M
  obtain ⟨h, N⟩ := N
  change g = f at hm
  change h = f at hn
  subst g h
  rw [Subsingleton.elim M N]


theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h N k
  exact uniqueRight h k⟩

end GapHomologyMaps.Proofs
