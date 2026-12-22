import GapLeibnizAdjunctionTransfers.Article

namespace GapLeibnizAdjunctionTransfers.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits Opposite

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨h⟩,⟨k⟩,F,G,a,X,Y,Z,x⟩
  exact (((Functor.leibnizAdjunction F G a).adj X).homEquiv Y Z).symm_apply_apply x⟩

end GapLeibnizAdjunctionTransfers.Proofs
