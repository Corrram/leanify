import GapDisjointFiniteCardinalityMaps.Article

namespace GapDisjointFiniteCardinalityMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨A,s,t,h,x⟩
  exact (Equiv.Finset.union s t h.down).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  rintro ⟨A,s,t,h,x⟩
  exact (Equiv.Finset.disjUnionEquiv s t h.down).symm_apply_apply x⟩

end GapDisjointFiniteCardinalityMaps.Proofs
