import GapInternalGroupHomLifts.Article

namespace GapInternalGroupHomLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,s,r,f,⟨h⟩⟩
  exact Category.id_comp (Grp.ofHom f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,s,r,f,⟨h⟩⟩
  exact Category.id_comp (AddGrp.ofHom f)⟩

end GapInternalGroupHomLifts.Proofs
