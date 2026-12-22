import GapTripartiteIncidences.Article

namespace GapTripartiteIncidences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, t, a, b, c⟩ h
  exact SimpleGraph.TripartiteFromTriangles.Graph.in₀₁_iff.mpr ⟨c, h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, C, t, a, b, c⟩ h
  exact SimpleGraph.TripartiteFromTriangles.Graph.in₀₂_iff.mpr ⟨b, h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, C, t, a, b, c⟩ h
  exact SimpleGraph.TripartiteFromTriangles.Graph.in₁₂_iff.mpr ⟨a, h⟩⟩

end GapTripartiteIncidences.Proofs
