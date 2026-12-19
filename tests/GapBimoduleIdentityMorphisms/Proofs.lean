import GapBimoduleIdentityMorphisms.Article

namespace GapBimoduleIdentityMorphisms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,A,B,X,Y,f⟩
  exact Category.id_comp (X := X) (Y := Y) f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,A,B,X,Y,f⟩
  exact ((Bimod.forget (A := A) (B := B)).mapIso f).hom_inv_id⟩

end GapBimoduleIdentityMorphisms.Proofs
