import GapNormalSylowProducts.Article

namespace GapNormalSylowProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ x
  exact Subtype.ext ((Sylow.directProductOfNormal x.2).apply_symm_apply x.1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ x
  exact Subtype.ext ((Sylow.directProductOfNormal x.2).symm_apply_apply x.1)⟩

end GapNormalSylowProducts.Proofs
