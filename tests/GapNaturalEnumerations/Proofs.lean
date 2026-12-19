import GapNaturalEnumerations.Article

namespace GapNaturalEnumerations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S, n⟩
  rfl⟩

end GapNaturalEnumerations.Proofs
