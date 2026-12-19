import GapCochainClassHomomorphisms.Article

namespace GapCochainClassHomomorphisms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,n,x,y⟩
  exact map_add (CohomologyClass.mkAddMonoidHom K L n) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,n,G,g,f,⟨h⟩,x⟩
  exact CohomologyClass.descAddMonoidHom_cohomologyClass f h x⟩

end GapCochainClassHomomorphisms.Proofs
