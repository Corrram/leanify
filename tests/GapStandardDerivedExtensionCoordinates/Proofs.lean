import GapStandardDerivedExtensionCoordinates.Article

namespace GapStandardDerivedExtensionCoordinates.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,X,Y,n,x⟩
  let _ := HasDerivedCategory.standard C
  exact Abelian.Ext.homEquiv.symm_apply_apply x⟩

end GapStandardDerivedExtensionCoordinates.Proofs
