import GapTapeData.Article

namespace GapTapeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro d e rfl
  cases d <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro d e X S T rfl rfl
  cases d
  · exact S.move_left_right
  · exact S.move_right_left⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x s t rfl
  exact Turing.ListBlank.tail_cons _ _⟩

end GapTapeData.Proofs
