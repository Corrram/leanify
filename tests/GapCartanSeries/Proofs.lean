import GapCartanSeries.Article

namespace GapCartanSeries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro n _ R _ x _
  exact lie_self x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro n _ R _ x _
  exact lie_self x.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro n _ R _ x _
  exact lie_self x.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro n _ R _ x _
  exact lie_self x.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ x
  exact lie_self x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ x
  exact lie_self x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ x
  exact lie_self x⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro R _ x
  exact lie_self x⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ x
  exact lie_self x⟩

end GapCartanSeries.Proofs
