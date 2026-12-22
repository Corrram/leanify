import GapMappingCoconeCocycles.Article

namespace GapMappingCoconeCocycles.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,M,f,⟨h⟩,m,x,y,⟨w⟩⟩
  exact Cocycle.δ_eq_zero (mappingCocone.descCocycle f x y rfl w) _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,M,f,⟨h⟩,m,x,y,⟨w⟩⟩
  exact Cocycle.δ_eq_zero (mappingCocone.liftCocycle f x y rfl w) _⟩

end GapMappingCoconeCocycles.Proofs
