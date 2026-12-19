import GapCubicTupleCorrespondence.Article

namespace GapCubicTupleCorrespondence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  exact Cubic.equiv.apply_symm_apply D⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ D
  exact Cubic.equiv.symm_apply_apply D⟩

end GapCubicTupleCorrespondence.Proofs
