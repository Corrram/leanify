import GapAbelianCoimageFactorizations.Article

namespace GapAbelianCoimageFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f,d⟩
  exact IsImage.lift_fac _ _⟩

end GapAbelianCoimageFactorizations.Proofs
