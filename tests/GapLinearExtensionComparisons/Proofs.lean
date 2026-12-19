import GapLinearExtensionComparisons.Article

namespace GapLinearExtensionComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,R,r,X,⟨l⟩,⟨h⟩,P,n,Y⟩
  exact (P.isoExt (R := R) n Y).hom_inv_id⟩

end GapLinearExtensionComparisons.Proofs
