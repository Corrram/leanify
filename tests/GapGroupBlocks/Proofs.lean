import GapGroupBlocks.Article

namespace GapGroupBlocks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ X _ x B rfl
  exact B.2.property.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ H T _
  exact T.2.property.nonempty_right⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro G _ X _ x B rfl
  exact B.2.property.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ H _ T _
  exact T.2.property.nonempty_right⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ H d _
  exact Quotient.exists_rep d.2⟩

end GapGroupBlocks.Proofs
