import GapPreadditiveYonedaComponents.Article

namespace GapPreadditiveYonedaComponents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,X,Y,⟨h⟩,f⟩
  rfl⟩

end GapPreadditiveYonedaComponents.Proofs
