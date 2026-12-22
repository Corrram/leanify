import GapSpanningCoverData.Article

namespace GapSpanningCoverData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ μ C E ⟨_, rfl⟩
  exact E.2.2.set_mem 0⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ μ C E _
  exact E.2.2.spanning⟩

end GapSpanningCoverData.Proofs
