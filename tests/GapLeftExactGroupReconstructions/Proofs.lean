import GapLeftExactGroupReconstructions.Article

namespace GapLeftExactGroupReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨b⟩,F⟩
  exact ((AddCommGrpCat.leftExactFunctorForgetEquivalence C).unitIso.app F).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨b⟩,F,⟨v⟩,X⟩
  exact (AddCommGrpCat.leftExactFunctorForgetEquivalence.unitIsoAux F X).hom_inv_id⟩

end GapLeftExactGroupReconstructions.Proofs
