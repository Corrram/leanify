import GapLinearExtensionRestrictions.Article

namespace GapLinearExtensionRestrictions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,C,c,a,v,F,G,⟨u⟩,⟨b⟩,⟨h⟩,⟨k⟩,e⟩
  exact (CategoryTheory.Free.ext R e).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M⟩
  exact CategoryTheory.Functor.map_id _ _⟩

end GapLinearExtensionRestrictions.Proofs
