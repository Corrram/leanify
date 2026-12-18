import GapLimitRefinementsData.Article

namespace GapLimitRefinementsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  rw [D.data.hc.lift_self]⟩

end GapLimitRefinementsData.Proofs
