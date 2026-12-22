import GapDiagramCells.Article

namespace GapDiagramCells.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨D, i, j⟩ h
  exact (YoungDiagram.mk_mem_col_iff (μ := D) (i := i) (j := j)).mpr ((YoungDiagram.mk_mem_row_iff (μ := D) (i := i) (j := j)).mp h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨D, i, j⟩ h
  change (i,j) ∈ YoungDiagram.ofRowLens _ D.rowLens_sorted
  rw [YoungDiagram.ofRowLens_to_rowLens_eq_self]
  exact YoungDiagram.mk_mem_row_iff.mp h⟩

end GapDiagramCells.Proofs
