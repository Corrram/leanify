import GapIncidentVerticesData.Article

namespace GapIncidentVerticesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro V G H _ A hA B hB x hx
  apply (hB x).mpr
  obtain ⟨y, h⟩ := (hA x).mp hx
  exact H.2.edge_vert h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro V E G _ A hA B hB x hx
  apply (hB x).mpr
  obtain ⟨e, y, h⟩ := (hA x).mp hx
  exact Graph.IsLink.left_mem h⟩

end GapIncidentVerticesData.Proofs
