import GapUpperTruncationExtensions.Article

namespace GapUpperTruncationExtensions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,⟨h⟩,K⟩
  exact (K.truncLEIso e).hom_inv_id⟩

end GapUpperTruncationExtensions.Proofs
