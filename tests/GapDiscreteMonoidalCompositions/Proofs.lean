import GapDiscreteMonoidalCompositions.Article

namespace GapDiscreteMonoidalCompositions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,N,n,K,k,f,g⟩
  exact (Discrete.monoidalFunctorComp f g).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,m,N,n,K,k,f,g⟩
  exact (Discrete.addMonoidalFunctorComp f g).hom_inv_id⟩

end GapDiscreteMonoidalCompositions.Proofs
