import GapSubmonoidUnitGroups.Article

namespace GapSubmonoidUnitGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro M _ S h _; exact h, by
  unfold claim0
  intro M _ S h e
  apply top_unique
  intro x _
  exact ⟨Submonoid.subset_closure (e x), Submonoid.subset_closure (e x⁻¹)⟩⟩

theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro M _ S h _; exact h, by
  unfold claim1
  intro M _ S h e
  apply top_unique
  intro x _
  exact ⟨AddSubmonoid.subset_closure (e x), AddSubmonoid.subset_closure (e (-x))⟩⟩

end GapSubmonoidUnitGroups.Proofs
