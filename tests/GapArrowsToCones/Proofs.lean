import GapArrowsToCones.Article

namespace GapArrowsToCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,X,G,k⟩
  exact Category.id_comp _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,X,G,k⟩
  exact Category.comp_id _⟩

end GapArrowsToCones.Proofs
