import GapTranscendentalEvaluation.Article

namespace GapTranscendentalEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ x
  exact RatFunc.algEquivOfTranscendental_apply x.1.val x.1.property x.2⟩

end GapTranscendentalEvaluation.Proofs
