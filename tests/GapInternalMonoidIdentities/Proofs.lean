import GapInternalMonoidIdentities.Article

namespace GapInternalMonoidIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,f⟩
  exact Category.id_comp (X := X) (Y := Y) f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,f⟩
  exact Category.id_comp (X := X) (Y := Y) f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,m,X,Y,f⟩
  exact Category.id_comp (X := X) (Y := Y) f⟩

end GapInternalMonoidIdentities.Proofs
