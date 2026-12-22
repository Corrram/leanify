import GapBifunctorComponentDescent.Article

namespace GapBifunctorComponentDescent.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,⟨t⟩,A,n,f,⟨⟨j,k⟩,h⟩⟩
  exact ι_mapBifunctorDesc f j k h⟩

end GapBifunctorComponentDescent.Proofs
