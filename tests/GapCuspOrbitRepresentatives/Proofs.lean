import GapCuspOrbitRepresentatives.Article

namespace GapCuspOrbitRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,⟨h⟩,x⟩
  exact surjective_cosetToCuspOrbit G x⟩

end GapCuspOrbitRepresentatives.Proofs
