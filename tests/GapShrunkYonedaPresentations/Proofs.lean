import GapShrunkYonedaPresentations.Article

namespace GapShrunkYonedaPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F⟩
  exact IsColimit.desc_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,X⟩
  exact IsColimit.desc_self _⟩

end GapShrunkYonedaPresentations.Proofs
