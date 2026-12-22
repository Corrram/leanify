import GapMonoOverFunctorLifts.Article

namespace GapMonoOverFunctorLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X⟩
  exact (MonoOver.liftId (X := X)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,F,G,⟨h⟩,⟨k⟩⟩
  exact (MonoOver.liftComp F G h k).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,F,G,⟨h⟩,⟨k⟩,e⟩
  exact (MonoOver.liftIso h k e).hom_inv_id⟩

end GapMonoOverFunctorLifts.Proofs
