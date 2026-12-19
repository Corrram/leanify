import GapProjectingFamilies.Article

namespace GapProjectingFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,i,f,g,x⟩
  rfl⟩

end GapProjectingFamilies.Proofs
