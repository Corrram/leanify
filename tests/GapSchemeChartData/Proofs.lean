import GapSchemeChartData.Article

namespace GapSchemeChartData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro i
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X A _ i _
  rfl⟩

end GapSchemeChartData.Proofs
