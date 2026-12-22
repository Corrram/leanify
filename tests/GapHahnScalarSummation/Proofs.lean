import GapHahnScalarSummation.Article

namespace GapHahnScalarSummation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,g⟩
  exact HahnSeries.SummableFamily.hsum_mul f g⟩

end GapHahnScalarSummation.Proofs
