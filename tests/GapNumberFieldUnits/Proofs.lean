import GapNumberFieldUnits.Article

namespace GapNumberFieldUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, ⟨n⟩⟩
  exact NumberField.Units.isMaxRank_fundSystem (K := K)⟩

end GapNumberFieldUnits.Proofs
