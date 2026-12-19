import GapCoconeTypeActions.Article

namespace GapCoconeTypeActions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,a,f,k⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F,a,G,k⟩
  rfl⟩

end GapCoconeTypeActions.Proofs
