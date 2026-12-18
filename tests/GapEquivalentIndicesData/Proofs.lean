import GapEquivalentIndicesData.Article

namespace GapEquivalentIndicesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,q,h,F,x⟩
  cases h.eq
  rfl⟩

end GapEquivalentIndicesData.Proofs
