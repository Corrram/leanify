import GapIndependentPartFamilies.Article

namespace GapIndependentPartFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,s,h,i⟩
  rfl⟩

end GapIndependentPartFamilies.Proofs
