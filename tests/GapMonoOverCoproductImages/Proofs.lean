import GapMonoOverCoproductImages.Article

namespace GapMonoOverCoproductImages.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,Y,F,⟨h⟩,⟨k⟩⟩
  exact (MonoOver.strongEpiMonoFactorisationSigmaDesc F).fac⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,Y,F,⟨h⟩,⟨k⟩⟩
  exact IsColimit.desc_self _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,J,j,Y,F,⟨h⟩,⟨k⟩,d⟩
  exact (MonoOver.liftStructOfHasStrongEpiMonoFactorisation F d).fac_right⟩

end GapMonoOverCoproductImages.Proofs
