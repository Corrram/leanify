import GapNaturalSearchOrder.Article

namespace GapNaturalSearchOrder.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,h⟩
  exact Nat.Upto.wf h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  cases a <;> cases b <;> decide⟩

end GapNaturalSearchOrder.Proofs
