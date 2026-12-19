import GapAdjoinedIntegralModels.Article

namespace GapAdjoinedIntegralModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,z,x⟩
  exact (AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly R z).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,U,⟨h⟩,x,⟨k⟩⟩
  exact FractionalIdeal.mem_adjoinIntegral_self U x k⟩

end GapAdjoinedIntegralModels.Proofs
