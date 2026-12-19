import GapDoubleComplexComponentDescent.Article

namespace GapDoubleComplexComponentDescent.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,⟨t⟩,A,n,f,⟨⟨j,k⟩,h⟩⟩
  exact K.ι_totalDesc f j k h⟩

end GapDoubleComplexComponentDescent.Proofs
