import GapDistinguishedQuotients.Article

namespace GapDistinguishedQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, I, g, ⟨c⟩, ⟨h⟩, x⟩
  exact h.algEquivQuotient.symm_apply_apply x⟩

end GapDistinguishedQuotients.Proofs
