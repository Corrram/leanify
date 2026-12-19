import GapAffineSectionPushouts.Article

namespace GapAffineSectionPushouts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,T,S,f,i,U,V,W,h,k⟩
  exact isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback i f) h.down k.down rfl U.property V.property W.property⟩

end GapAffineSectionPushouts.Proofs
