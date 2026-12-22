import GapMonoOverExtremalImages.Article

namespace GapMonoOverExtremalImages.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,⟨h⟩⟩
  exact (MonoOver.mapTop f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,⟨h⟩,⟨i⟩,⟨k⟩⟩
  exact (MonoOver.mapBot f).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,z,⟨h⟩,X⟩
  exact (MonoOver.botCoeIsoZero (B := X)).hom_inv_id⟩

end GapMonoOverExtremalImages.Proofs
