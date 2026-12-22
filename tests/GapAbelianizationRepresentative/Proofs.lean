import GapAbelianizationRepresentative.Article

namespace GapAbelianizationRepresentative.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact Abelianization.equivOfComm.symm_apply_apply x⟩

end GapAbelianizationRepresentative.Proofs
