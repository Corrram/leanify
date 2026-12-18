import GapManifoldChartsData.Article

namespace GapManifoldChartsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M
  let := M.2.1.2.topSpaceM
  let := M.2.1.2.chartedSpace
  exact mem_chart_source _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro c h
  exact c.2.1.symm' _ h⟩

end GapManifoldChartsData.Proofs
