import GapParallelStarEndomorphisms.Article

namespace GapParallelStarEndomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ A _ _ _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ A _ _ _ _ x
  ext y
  exact Subtype.ext_iff⟩

end GapParallelStarEndomorphisms.Proofs
