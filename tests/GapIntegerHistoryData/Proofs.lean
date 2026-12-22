import GapIntegerHistoryData.Article

namespace GapIntegerHistoryData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  exact Int.strongRec_of_lt (m := a.1) (n := a.1 - 1) (by omega)⟩

end GapIntegerHistoryData.Proofs
