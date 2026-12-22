import GapCanonicalDiagramPresentations.Article

namespace GapCanonicalDiagramPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,⟨h⟩⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,⟨h⟩⟩
  exact IsColimit.desc_self _⟩

end GapCanonicalDiagramPresentations.Proofs
