import GapBranchingTreeCoordinates.Article

namespace GapBranchingTreeCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro t
  exact ⟨(WType.equivSigma (fun n : ℕ => Fin n)).symm_apply_apply t, WType.depth_pos t⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro a
  exact (WType.NatαEquivPUnitSumPUnit : WType.Natα ≃ PUnit.{1} ⊕ PUnit.{1}).symm_apply_apply a⟩

end GapBranchingTreeCoordinates.Proofs
