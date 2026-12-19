import GapTripartiteFaces.Article

namespace GapTripartiteFaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, t, ⟨a, b, c⟩, h⟩
  exact SimpleGraph.TripartiteFromTriangles.Rel.in₀₁ h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  rintro ⟨A, B, C, t, ⟨a, b, c⟩, h⟩
  exact SimpleGraph.TripartiteFromTriangles.toTriangle_is3Clique h⟩

end GapTripartiteFaces.Proofs
