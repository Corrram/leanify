import GapCellAttachments.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCellAttachments.Proofs
open GapCellAttachments Leanify.Types CategoryTheory

attribute [local instance] JFCellShape.lin JFCellShape.bot JFCellShape.succ JFCellShape.wf

theorem monotone {C : Type} [Leanify.Types.SmallCategory C] {W V : Set (ArrowsOf C)}
    {X Y : C} {f : X ⟶ Y} (h : JFCellTransfiniteOf W f) (s : W ⊆ V) : JFCellTransfiniteOf V f := by
  obtain ⟨J,⟨t⟩⟩ := h
  exact ⟨J, ⟨t.ofLE (fun _ _ _ a => s a)⟩⟩

theorem jointOne {C : Type} [Leanify.Types.SmallCategory C] (P : JFCellAttachmentOf C) :
    JFCellAttachmentJointOf P := by
  intro Z f g h k
  exact P.data.hom_ext h k

theorem jointMany {C : Type} [Leanify.Types.SmallCategory C] (P : JFCellComplexOf C) :
    JFCellComplexJointOf P := by
  intro Z f g h k
  exact P.data.hom_ext h k

theorem bottomEpi {C : Type} [Leanify.Types.SmallCategory C] {P : JFCellAttachmentOf C}
    (i : JFCellAttachmentIndexOf C) (k : JFCellAttachmentIndexForOf P i)
    (h : Epi (JFCellInclusionOf i)) : Epi (JFCellBaseOf P) := by
  change i.1 = P at k
  subst P
  exact epi_of_epi_fac (i.1.data.cell_def i.2).symm

theorem stageEpi {C : Type} [Leanify.Types.SmallCategory C] (i : JFCellComplexIndexOf C)
    (h : Epi (JFCellComplexInclusionOf i)) : JFCellComplexStageOf i := by
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ h (show (i.1.data.attachCells i.2.j i.2.hj).cell i.2.k ≫
    i.1.data.incl.app (Order.succ i.2.j) = JFCellComplexInclusionOf i from rfl)

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact monotone h.1 h.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i P Z f g h k
  exact jointOne P Z f g h k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i P Z f g h k
  exact jointMany P Z f g h k⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i i k h
  exact bottomEpi i k h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  rename_i i _ h
  exact stageEpi i h⟩

end GapCellAttachments.Proofs
