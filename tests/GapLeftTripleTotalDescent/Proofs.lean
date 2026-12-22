import GapLeftTripleTotalDescent.Article

namespace GapLeftTripleTotalDescent.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,M,⟨w⟩,⟨t⟩,⟨g⟩,A,n,f,⟨⟨j,k,l⟩,h⟩⟩
  exact mapBifunctor₁₂.ι_mapBifunctor₁₂Desc f j k l h⟩

end GapLeftTripleTotalDescent.Proofs
