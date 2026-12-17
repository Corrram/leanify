import GapWordData.Article

namespace GapWordData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X u v w rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X u v w rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X c d rfl
  exact Computation.tail_think c⟩

end GapWordData.Proofs
