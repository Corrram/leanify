import GapLocallyRingedGluing.Article

namespace GapLocallyRingedGluing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact LocallyRingedGlueMapEquiv.symm_apply_apply x⟩

end GapLocallyRingedGluing.Proofs
