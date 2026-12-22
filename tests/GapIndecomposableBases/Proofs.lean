import GapIndecomposableBases.Article

namespace GapIndecomposableBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I x i hi
  exact hi.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I x i hi
  exact hi.1⟩

end GapIndecomposableBases.Proofs
