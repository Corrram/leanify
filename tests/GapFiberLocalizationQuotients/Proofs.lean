import GapFiberLocalizationQuotients.Article

namespace GapFiberLocalizationQuotients.Proofs
open Leanify.Types

set_option maxRecDepth 4096 in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,Q,b,⟨t⟩,x⟩
  exact (Ideal.Fiber.localizationAlgEquivQuotient P.asIdeal Q.asIdeal).symm_apply_apply x⟩

end GapFiberLocalizationQuotients.Proofs
