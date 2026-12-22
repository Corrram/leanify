import GapOrbitCoordinates.Article

namespace GapOrbitCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ X _ _ x
  exact (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ X _ _ x
  exact (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ X _ _ x h
  exact (congrArg (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X) h.symm).trans ((MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).apply_symm_apply x)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ X _ x
  exact (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ X _ x
  exact (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X).apply_symm_apply x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ X _ x h
  exact (congrArg (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X) h.symm).trans ((AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X).apply_symm_apply x)⟩

end GapOrbitCoordinates.Proofs
