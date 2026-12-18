import GapDiagramCountsData.Article

namespace GapDiagramCountsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  exact congrArg Nat.cast p.count_U_eq_count_D.symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro c
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, c.2.zero_mem⟩)⟩

end GapDiagramCountsData.Proofs
