import GapSetFamilyInclusions.Article

namespace GapSetFamilyInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,I,f⟩
  intro i x
  rfl⟩

end GapSetFamilyInclusions.Proofs
