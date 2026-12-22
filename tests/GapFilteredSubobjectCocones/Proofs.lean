import GapFilteredSubobjectCocones.Article

namespace GapFilteredSubobjectCocones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨y⟩,J,j,X,F,d,⟨m⟩,⟨l⟩,⟨h⟩⟩
  exact IsColimit.desc_self _⟩

end GapFilteredSubobjectCocones.Proofs
