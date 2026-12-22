import GapSylowNormalizerCosets.Article

namespace GapSylowNormalizerCosets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ x
  let : Fact x.1.1.Prime := ⟨x.1.2⟩
  exact congrArg (fun y : Sylow x.1.1 G => (⟨x.1,x.2.1,y⟩ : SylowNormalizerPair G)) ((Sylow.equivQuotientNormalizer x.2.1).symm_apply_apply x.2.2)⟩

end GapSylowNormalizerCosets.Proofs
