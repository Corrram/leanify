import GapNormalCoinvariants.Article

namespace GapNormalCoinvariants.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ x
  let _ := x.2.property
  exact Rep.coinvariantsShortComplex_shortExact x.1 x.2.val⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ G _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ G _ x
  rfl⟩

end GapNormalCoinvariants.Proofs
