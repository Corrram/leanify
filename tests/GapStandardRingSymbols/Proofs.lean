import GapStandardRingSymbols.Article

namespace GapStandardRingSymbols.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,k⟩
  intro x y z
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

end GapStandardRingSymbols.Proofs
