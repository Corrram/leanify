import GapOrientedGraphEdges.Article

namespace GapOrientedGraphEdges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, G, d⟩
  exact congrArg (Sigma.mk X) d.edge_symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro d
  rfl⟩

end GapOrientedGraphEdges.Proofs
