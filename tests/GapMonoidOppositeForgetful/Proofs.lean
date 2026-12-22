import GapMonoidOppositeForgetful.Article

namespace GapMonoidOppositeForgetful.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X⟩
  exact ((MonObj.mopEquivCompForgetIso (C := C)).app X).hom_inv_id⟩

end GapMonoidOppositeForgetful.Proofs
