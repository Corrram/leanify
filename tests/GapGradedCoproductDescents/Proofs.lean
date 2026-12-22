import GapGradedCoproductDescents.Article

namespace GapGradedCoproductDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,f,⟨h⟩,j⟩
  exact (X.isColimitCofanMapObj f j).desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,f,⟨h⟩,j⟩
  exact (X.isColimitCofanMapObj f j).desc_self⟩

end GapGradedCoproductDescents.Proofs
