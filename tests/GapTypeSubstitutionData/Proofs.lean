import GapTypeSubstitutionData.Article

namespace GapTypeSubstitutionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,F,X,x⟩ y rfl
  rfl⟩

end GapTypeSubstitutionData.Proofs
