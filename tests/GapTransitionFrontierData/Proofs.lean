import GapTransitionFrontierData.Article

namespace GapTransitionFrontierData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X T
  exact Finset.mem_singleton_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X T
  rfl⟩

end GapTransitionFrontierData.Proofs
