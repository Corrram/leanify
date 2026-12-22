import GapFormalSymbolsData.Article

namespace GapFormalSymbolsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro c s rfl
  exact Nat.cast_zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro a p q ⟨rfl,rfl⟩
  rfl⟩

end GapFormalSymbolsData.Proofs
