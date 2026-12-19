import GapKummerAutomorphismParameters.Article

namespace GapKummerAutomorphismParameters.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,n,⟨z⟩,h,a,u,x⟩
  exact (autAdjoinRootXPowSubCEquiv h.down (a := a) u.down).symm_apply_apply x⟩

end GapKummerAutomorphismParameters.Proofs
