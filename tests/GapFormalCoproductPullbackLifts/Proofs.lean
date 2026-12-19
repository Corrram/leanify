import GapFormalCoproductPullbackLifts.Article

namespace GapFormalCoproductPullbackLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,pb,h⟩
  exact (FormalCoproduct.isLimitPullbackCone f g pb h).lift_self⟩

end GapFormalCoproductPullbackLifts.Proofs
