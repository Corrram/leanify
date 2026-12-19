import GapMonoidCorepresentations.Article

namespace GapMonoidCorepresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact (MonCat.coyonedaObjIsoForget.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact (AddMonCat.coyonedaObjIsoForget.app X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X
  exact (CommMonCat.coyonedaObjIsoForget.app X).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X
  exact (AddCommMonCat.coyonedaObjIsoForget.app X).hom_inv_id⟩

end GapMonoidCorepresentations.Proofs
