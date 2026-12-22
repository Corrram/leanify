import GapWalkDarts.Article

namespace GapWalkDarts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, u, v, p, h⟩
  exact congrArg (fun d => (⟨V, G, d⟩ : GraphWalkDart)) (SimpleGraph.Walk.firstDart_eq_head_darts h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, u, v, p, h⟩
  exact congrArg (fun d => (⟨V, G, d⟩ : GraphWalkDart)) (SimpleGraph.Walk.lastDart_eq_getLast_darts h)⟩

end GapWalkDarts.Proofs
