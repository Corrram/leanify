import GapMulFreeWordCounts.Article

namespace GapMulFreeWordCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  exact FreeMonoid.reverse_reverse⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x
  classical
  exact Set.ext fun s => FreeMonoid.mem_symbols⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x s
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X x s
  exact congrArg (MulFreeWordCount s) FreeMonoid.reverse_reverse.symm⟩

end GapMulFreeWordCounts.Proofs
