import GapInternalGroupFunctorTransport.Article

namespace GapInternalGroupFunctorTransport.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact (GrpTypeEquivalenceGrp.functor.mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact (GrpTypeEquivalenceGrp.inverse.mapIso f).hom_inv_id⟩

end GapInternalGroupFunctorTransport.Proofs
