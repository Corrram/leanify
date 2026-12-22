import GapReducedMinimalFactors.Article

namespace GapReducedMinimalFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, ⟨n⟩, x, ⟨p, hp⟩⟩
  rfl⟩

end GapReducedMinimalFactors.Proofs
