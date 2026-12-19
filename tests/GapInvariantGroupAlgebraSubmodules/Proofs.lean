import GapInvariantGroupAlgebraSubmodules.Article

namespace GapInvariantGroupAlgebraSubmodules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact (Representation.mapSubmodule ρ).symm_apply_apply x⟩

end GapInvariantGroupAlgebraSubmodules.Proofs
