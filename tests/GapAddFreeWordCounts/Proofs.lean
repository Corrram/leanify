import GapAddFreeWordCounts.Article

namespace GapAddFreeWordCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  exact FreeAddMonoid.reverse_reverse⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x
  classical
  exact Set.ext fun s => FreeAddMonoid.mem_symbols⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x s
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X x s
  exact congrArg (AddFreeWordCount s) FreeAddMonoid.reverse_reverse.symm⟩

end GapAddFreeWordCounts.Proofs
