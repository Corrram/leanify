import GapGroupColimitRelations.Article

namespace GapGroupColimitRelations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,e,F,i,k,f,x⟩
  exact AddSubgroup.subset_closure ⟨i,k,f,x,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,e,F,s,⟨h⟩,q,i⟩
  exact (AddCommGrpCat.Colimits.isColimit_of_bijective_desc F s h).fac q i⟩

end GapGroupColimitRelations.Proofs
