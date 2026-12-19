import GapImagesOfFixedGraph.Article

namespace GapImagesOfFixedGraph.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_graph_iff]
  exact eq_comm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  rfl⟩

end GapImagesOfFixedGraph.Proofs
