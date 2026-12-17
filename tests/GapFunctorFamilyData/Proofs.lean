import GapFunctorFamilyData.Article

namespace GapFunctorFamilyData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,I,F,X,i,p⟩ y rfl
  rfl⟩

end GapFunctorFamilyData.Proofs
