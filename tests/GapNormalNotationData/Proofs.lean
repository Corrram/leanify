import GapNormalNotationData.Article

namespace GapNormalNotationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x a b ⟨rfl,rfl⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro D T rfl
  rfl⟩

end GapNormalNotationData.Proofs
