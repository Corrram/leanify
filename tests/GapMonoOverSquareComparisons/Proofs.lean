import GapMonoOverSquareComparisons.Article

namespace GapMonoOverSquareComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,A,B,g,⟨k⟩,⟨h⟩⟩
  exact (MonoOver.pullbackObjIsoOfIsPullback f A B g h).hom_inv_id⟩

end GapMonoOverSquareComparisons.Proofs
