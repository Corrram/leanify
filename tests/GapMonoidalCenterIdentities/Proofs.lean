import GapMonoidalCenterIdentities.Article

namespace GapMonoidalCenterIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y⟩
  exact MonoidalCategory.id_tensorHom_id X Y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y⟩
  exact MonoidalCategory.whiskerLeft_id X Y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,m,X,Y⟩
  exact MonoidalCategory.id_whiskerRight X Y⟩

end GapMonoidalCenterIdentities.Proofs
