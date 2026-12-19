import GapOrderedTupleGraphs.Article

namespace GapOrderedTupleGraphs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, l, n, f, i⟩
  exact congrArg (fun y => (⟨A, l, n, f, y⟩ : TupleGraphVertex)) (Tuple.graphEquiv₂_apply f i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, l, n, f, i⟩
  rfl⟩

end GapOrderedTupleGraphs.Proofs
