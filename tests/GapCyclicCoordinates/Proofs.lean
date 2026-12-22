import GapCyclicCoordinates.Article

namespace GapCyclicCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ x
  exact (zmodCyclicMulEquiv (inferInstance : IsCyclic G)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ d x
  exact (zmodMulEquivOfGenerator d.property rfl).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ _
  exact map_one (zmodCyclicMulEquiv (inferInstance : IsCyclic G)).symm⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ _ x
  exact (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)).apply_symm_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ _ d x
  exact (zmodAddEquivOfGenerator d.property rfl).apply_symm_apply x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ _
  exact map_zero (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)).symm⟩

end GapCyclicCoordinates.Proofs
